import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s41749 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 8707908135768241799218) (lf 57349)) (node (lf 2214830105) (lf 131948912115747) (lf 2214830105) (lf 2214830105)) (node (lf 127007486173319) (lf 100060390408232) (lf 127007486173319) (lf 127007486173319)) (node (lf 15906726059) (lf 1062963868517261392) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 3244363) (lf 1062977068562481256) (lf 13624500363)) (node (lf 1941693) (lf 1116971880478474256) (lf 1941693) (lf 1941693)) (node (lf 62127843434569) (lf 7896071250339426730030) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852679219) (lf 8117459179931387346952) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 3178869) (lf 14161191059) (lf 14161191059)) (node (lf 1548437) (lf 963853888912687128) (lf 1548437) (lf 1548437)) (node (lf 14430134471) (lf 9298276008120105762874) (lf 14430134471) (lf 14430134471)) (node (lf 17249018041) (lf 936830091722620948) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537361547) (lf 878304192388087836) (lf 10537361547) (lf 10537361547)) (node (lf 1423205656064114716) (lf 981870486713860124) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1810641) (lf 9298239993616737894484) (lf 1810641) (lf 1810641)) (node (lf 2105583) (lf 891820489767960618) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409359877) (lf 3195179) (lf 8560226100085774745656) (lf 1409359877)) (node (lf 319523) (lf 1117009268907638868) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 1135009369000722472) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980517101) (lf 747672308155727880) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301739535) (lf 3162451) (lf 8707854105766852788298) (lf 5301739535)) (node (lf 131403384938639) (lf 9297996761853464100880) (lf 131403384938639) (lf 131403384938639)) (node (lf 50033483997203) (lf 9150566940944269787182) (lf 50033483997203) (lf 50033483997203)) (node (lf 13724936103172250681444) (lf 7674512144379207122956) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 117108525670547) (lf 3391869) (lf 117108525670547) (lf 117108525670547)) (node (lf 100617327796375) (lf 8855256894083166552088) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626206978123) (lf 9150539929242110165056) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250203) (lf 1044942875622440980) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569869) (lf 116561319460904) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472861) (lf 8043600157037493141532) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990851) (lf 115461539487826) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 846777889042399280) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1122313) (lf 3326259) (lf 7674755365147364638780) (lf 1122313)) (node (lf 1035927981531652230) (lf 6420151563962208682000) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7315529741) (lf 954876376337989672) (lf 7315529741) (lf 7315529741)) (node (lf 16040911055) (lf 1044909887320358920) (lf 16040911055) (lf 16040911055))) (node (node (lf 26939175837705) (lf 3440987) (lf 26939175837705) (lf 26939175837705)) (node (lf 11215908654132681310224) (lf 7822347307946563190800) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8929206034056095482002) (lf 1135007169977581622) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 882803392895139852) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 878285499884830736) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023577) (lf 954846689523990552) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003407790235) (lf 963886874261880904) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245805) (lf 1044926379994775590) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914654638221) (lf 1135014320159031342) (lf 103914654638221) (lf 103914654638221)) (node (lf 96716463925156082222497824) (lf 963856087936204828) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16577781959) (lf 107764958707754) (lf 16577781959) (lf 16577781959)) (node (lf 3293443) (lf 1098981670956531760) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9664798854) (lf 3440961) (lf 990902981850005578) (lf 9664798854)) (node (lf 10994736874783047434250) (lf 702640711539064848) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405666967751) (lf 1117012562409111592) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279994892218925104) (lf 7305757404690416893960) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 114909770817677) (lf 3211625) (lf 114909770817677) (lf 114909770817677)) (node (lf 1089973376620322962) (lf 6715317487938654404632) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14832804037) (lf 9150449853951027707962) (lf 14832804037) (lf 14832804037)) (node (lf 66528440295481) (lf 1062957273595084812) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10268893321) (lf 107212584583192) (lf 10268893321) (lf 10268893321)) (node (lf 94905178124558541550665754) (lf 8043744270026546003992) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369885) (lf 8043735292514105196622) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345000124) (lf 1062957275339915302) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 221199) (lf 981891933633462330) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 9298140883638609985564) (lf 1630403) (lf 1630403)) (node (lf 136905372803303) (lf 111063829307466) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490065) (lf 1098999263142838320) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 155655) (lf 3359007) (lf 8707709980683172020280) (lf 155655)) (node (lf 4362346521) (lf 138546787188803) (lf 4362346521) (lf 4362346521)) (node (lf 1035941177349128326) (lf 981884780365135912) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250155) (lf 5460866824533992112136) (lf 16846250155) (lf 16846250155))) (node (node (lf 1946296333) (lf 3457357) (lf 7748542346939895201862) (lf 1946296333)) (node (lf 1433647) (lf 783705504831881232) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 9298023799943902789678) (lf 5436416017) (lf 5436416017)) (node (lf 16443662547) (lf 8117504215927661133832) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161240211) (lf 3309941) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675520901268) (lf 1134990677302902808) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 14430036119) (lf 981890277923422272) (lf 14430036119) (lf 14430036119)) (node (lf 8389615731) (lf 882803393432010772) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698111123) (lf 954870333855924252) (lf 14698111123) (lf 14698111123)) (node (lf 106115557187741) (lf 6862972507520915324956) (lf 106115557187741) (lf 106115557187741)) (node (lf 2105553) (lf 9150666042126304673878) (lf 2105553) (lf 2105553)) (node (lf 2056383) (lf 990899681570291754) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4764803079) (lf 3326251) (lf 9003002001051137835064) (lf 4764803079)) (node (lf 30239724216359) (lf 1117010368419266646) (lf 30239724216359) (lf 30239724216359)) (node (lf 981897982089117834) (lf 963875879145439272) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211047) (lf 8117315064743311228936) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745239183) (lf 3342675) (lf 9003074071839315427408) (lf 11745239183)) (node (lf 1071961176664227982) (lf 7896071233846752313360) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438002440724053245970) (lf 7084387493895012302902) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936103172250566740) (lf 882796795825274892) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14295474325) (lf 3506557) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651925142) (lf 837753098406936600) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961242) (lf 9150548936441364922432) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 7748542319452104507412) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280076) (lf 136352529055784) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 7896044218846057807900) (lf 16980091037) (lf 16980091037)) (node (lf 7852630117) (lf 107764958429192) (lf 7852630117) (lf 7852630117)) (node (lf 17249018097) (lf 936849882931986480) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 40133852209159) (lf 3522871) (lf 8560280145480326545468) (lf 40133852209159)) (node (lf 31338833174537) (lf 684626313029550096) (lf 31338833174537) (lf 31338833174537)) (node (lf 1495254456089575436) (lf 1117005965339246632) (lf 1495254456089575436) (lf 1495254456089575436)) (node (lf 1974385) (lf 8560090965708674318344) (lf 1974385) (lf 1974385))) (node (node (lf 44533509398537) (lf 3178845) (lf 44533509398537) (lf 44533509398537)) (node (lf 11289920815357227327522) (lf 8043735258429244735504) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327135158293) (lf 9150539923744552026166) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 8560117989505461846028) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 878301992559493136) (lf 1253401) (lf 1253401)) (node (lf 16711622839) (lf 1116976278525247512) (lf 16711622839) (lf 16711622839)) (node (lf 1126020867820175514) (lf 1135023662652096584) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 139105067180221) (lf 8560118003799113007142) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121508719730829) (lf 927848737836482614) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268019740704) (lf 1134992876326420508) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1908841) (lf 13154902064) (lf 1908841) (lf 1908841)) (node (lf 3178761) (lf 115461874925616) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2885787659) (lf 3547567) (lf 945870284111102032) (lf 2885787659)) (node (lf 15772016811) (lf 8855139796094808195088) (lf 15772016811) (lf 15772016811)) (node (lf 113813078204559) (lf 1135043453861691432) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419347177) (lf 9002857859474782650376) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 936828446616682632) (lf 3195245) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16443187379) (lf 7600761203478323494936) (lf 16443187379) (lf 16443187379)) (node (lf 14295802005) (lf 981886979388538938) (lf 14295802005) (lf 14295802005)) (node (lf 13872496543863466164280) (lf 8117477196528920117260) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268876937) (lf 878307490654584856) (lf 10268876937) (lf 10268876937)) (node (lf 138001260044443) (lf 9298140881439586730008) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832853149) (lf 8043744299713359953998) (lf 14832853149) (lf 14832853149)) (node (lf 1056891) (lf 8560226090190170095654) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 107215269199936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14228693186) (lf 819750793317302312) (lf 14228693186) (lf 14228693186)) (node (lf 16644907238) (lf 114362363404368) (lf 16644907238) (lf 16644907238)) (node (lf 3227925) (lf 891820490304831538) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 936856486981271608) (lf 1138823)) (node (lf 12953329821) (lf 981897981551394894) (lf 12953329821) (lf 12953329821)) (node (lf 44535120453641) (lf 864793387331960872) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584194667) (lf 882782501905465352) (lf 7584194667) (lf 7584194667))) (node (node (lf 9731940491) (lf 3408207) (lf 8707854103567829532742) (lf 9731940491)) (node (lf 61026184060967) (lf 9150368766067990708240) (lf 61026184060967) (lf 61026184060967)) (node (lf 16174948559) (lf 7822347324439237607470) (lf 16174948559) (lf 16174948559)) (node (lf 16846315731) (lf 8117513223126915891208) (lf 16846315731) (lf 16846315731))) (node (node (lf 46731190542357) (lf 3424633) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508531) (lf 8855220865286147522584) (lf 65424767508531) (lf 65424767508531)) (node (lf 2040023) (lf 7822347334334842257472) (lf 2040023) (lf 2040023)) (node (lf 8255266907) (lf 882808890990231572) (lf 8255266907) (lf 8255266907))) (node (node (lf 8043618171440365453450) (lf 1116999920441557020) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 8043564128240474112028) (lf 12685107357) (lf 12685107357)) (node (lf 876647) (lf 9298276037806919712880) (lf 876647) (lf 876647)) (node (lf 1153058960071049406) (lf 8560226092389193351210) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 11208302727) (lf 3211569) (lf 891820490975920188) (lf 11208302727)) (node (lf 100617059360903) (lf 1117012562409111619) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241787979) (lf 1135012667535654952) (lf 6241787979) (lf 6241787979)) (node (lf 7449960495) (lf 882798994580127752) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745222791) (lf 3359063) (lf 9003074078436385194076) (lf 11745222791)) (node (lf 62125695688745) (lf 9298023783451228373008) (lf 62125695688745) (lf 62125695688745)) (node (lf 133605361361107) (lf 8855301946572114755638) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980549875) (lf 828739301008605196) (lf 16980549875) (lf 16980549875))) (node (node (lf 5838675991) (lf 3408255) (lf 5838675991) (lf 5838675991)) (node (lf 35737953558569) (lf 864774696171208728) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139091) (lf 9298239982621621616704) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366109) (lf 8560280123490093989908) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914386186389) (lf 878307492130979886) (lf 103914386186389) (lf 103914386186389)) (node (lf 516143) (lf 864776895194464284) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 107761535541260) (lf 7047274535) (lf 7047274535)) (node (lf 17248952513) (lf 1062950674377408560) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 40134926082057) (lf 3522875) (lf 936857587298205766) (lf 40134926082057)) (node (lf 57728186064937) (lf 8043465042451602014224) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535523106831) (lf 1080980466318344232) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722695729) (lf 7305739390291907379208) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 82209907429036952849072140) (lf 3514795) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12282388627) (lf 8043744265628499492880) (lf 12282388627) (lf 12282388627)) (node (lf 14832804051) (lf 8855419040162426601526) (lf 14832804051) (lf 14832804051)) (node (lf 16577880247) (lf 8117414146134136815628) (lf 16577880247) (lf 16577880247))) (node (node (lf 84626873552489231146975240) (lf 927848735286345744) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16711622809) (lf 8043708241229526974488) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605909) (lf 1135024762163740744) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224653533) (lf 7674692302657953431590) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117414157133615939724) (lf 1080971125167358006) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445602264933595545760) (lf 9150512887853136592924) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66528037642313) (lf 107764085678130) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326217) (lf 134153572876336) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597722763) (lf 3260743) (lf 1098992671441977424) (lf 9597722763)) (node (lf 1053944579064422538) (lf 837748699420753936) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 936862535504150670) (lf 7084387489496965791790) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9445818464107210014928) (lf 945863683014803464) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 2007219) (lf 9297861658262689251352) (lf 2007219) (lf 2007219)) (node (lf 9003002017000365523092) (lf 8855392020763685584954) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130793) (lf 747678905225494548) (lf 16712130793) (lf 16712130793))) (node (node (lf 12416393353) (lf 963877532842246168) (lf 12416393353) (lf 12416393353)) (node (lf 9224227824150619963546) (lf 783712100156768284) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353237) (lf 9150566958536455831630) (lf 16980353237) (lf 16980353237)) (node (lf 1007735) (lf 107763548422186) (lf 1007735) (lf 1007735))) (node (node (lf 1564833) (lf 981891934036115520) (lf 1564833) (lf 1564833)) (node (lf 43435608825863) (lf 927837185984806952) (lf 43435608825863) (lf 43435608825863)) (node (lf 7315742795) (lf 127556503011423) (lf 7315742795) (lf 7315742795)) (node (lf 3375385) (lf 990899682107162674) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597579) (lf 3309863) (lf 1062957276547874872) (lf 1597579)) (node (lf 1319065) (lf 963886881576763476) (lf 1319065) (lf 1319065)) (node (lf 1477237857751474184) (lf 963872580610506792) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 13429788193594314408036) (lf 6936642379230459625480) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1171471) (lf 3539279) (lf 8707800062571324244042) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 9150404794865009737744) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131955422773392) (lf 8855392014166615818286) (lf 131955422773392) (lf 131955422773392)) (node (lf 2007157) (lf 8707908112678497615880) (lf 2007157) (lf 2007157))) (node (node (lf 10182981046450943836164) (lf 3539321) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407757334) (lf 819738699897421848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2039961) (lf 9298086860234290741312) (lf 2039961) (lf 2039961)) (node (lf 16980599003) (lf 909834886801080340) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537319477269) (lf 107214866432040) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953559197) (lf 7084369465202851627036) (lf 12953559197) (lf 12953559197)) (node (lf 1990887) (lf 105015709261880) (lf 1990887) (lf 1990887)) (node (lf 8658067521) (lf 846774590507466800) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208417415) (lf 3195187) (lf 990899682778251324) (lf 11208417415)) (node (lf 100067236438150) (lf 1135039060579942512) (lf 100067236438150) (lf 100067236438150)) (node (lf 6241738765) (lf 119852807815208) (lf 6241738765) (lf 6241738765)) (node (lf 16175194319) (lf 107761266720776) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 3490135) (lf 1187857) (lf 1187857)) (node (lf 35737416572945) (lf 981863889644355600) (lf 35737416572945) (lf 35737416572945)) (node (lf 8929206034056162730178) (lf 963870381587365942) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980549845) (lf 945832893065068556) (lf 16980549845) (lf 16980549845))) (node (node (lf 12282175639) (lf 3539327) (lf 12282175639) (lf 12282175639)) (node (lf 66524279136297) (lf 8855301930079440338968) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139035) (lf 981897974504865864) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658419804) (lf 828753594659766310) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121508719730843) (lf 963877534318641198) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564847) (lf 8855301932278463594524) (lf 1564847) (lf 1564847)) (node (lf 15638257863) (lf 990873288258060308) (lf 15638257863) (lf 15638257863)) (node (lf 3195139) (lf 945859281344233520) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760605869319544422404) (lf 3326269) (lf 1062958376864809030) (lf 79791760605869319544422404)) (node (lf 1400875) (lf 702640709391581200) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 1080981565829988392) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991999184944) (lf 8560117987306438590472) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 114908697059469) (lf 3260771) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308920467) (lf 9150666003643397701648) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206611) (lf 7600923351756606799930) (lf 134705007206611) (lf 134705007206611)) (node (lf 9150697582724241866934) (lf 936856484028481548) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330428900450345598984) (lf 1080971122617221136) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064487979) (lf 8043735262827291246616) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 1117024657037197384) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664395965) (lf 936856485773312038) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270359) (lf 107214866546746) (lf 270359) (lf 270359)) (node (lf 581699) (lf 8043744272225569259548) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820872) (lf 107764756766780) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375377) (lf 990907372917112880) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11476787339) (lf 3424585) (lf 1098993770953605202) (lf 11476787339)) (node (lf 12684976269) (lf 954842291477217296) (lf 12684976269) (lf 12684976269)) (node (lf 1712209) (lf 9297996778346138517550) (lf 1712209) (lf 1712209)) (node (lf 1153054011731804368) (lf 1098986070345678856) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5570453523) (lf 3457393) (lf 5570453523) (lf 5570453523)) (node (lf 16443220153) (lf 864774695634141208) (lf 16443220153) (lf 16443220153)) (node (lf 12617996332616565440534) (lf 8855419042361449857082) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712114409) (lf 828743699055116308) (lf 16712114409) (lf 16712114409))) (node (node (lf 6107144219) (lf 1135014318682636312) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 85766739132444) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135028616763703452) (lf 8855419056655101018196) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 974943) (lf 882803394908405802) (lf 974943) (lf 974943))) (node (node (lf 1237135) (lf 113262784528456) (lf 1237135) (lf 1237135)) (node (lf 98531217821732469624815622) (lf 1080959575597105192) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181262891) (lf 134153573490804) (lf 7181262891) (lf 7181262891)) (node (lf 3490073) (lf 8560235103986494619698) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 90117) (lf 3473693) (lf 882808893406150712) (lf 90117)) (node (lf 2214830097) (lf 131948912115779) (lf 2214830097) (lf 2214830097)) (node (lf 127008023044231) (lf 927841584031383592) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943819) (lf 1044950569250971730) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 3293515) (lf 1099005865581510760) (lf 7453250302387237781643)) (node (lf 1941645) (lf 1134986279256391696) (lf 1941645) (lf 1941645)) (node (lf 44535523123217) (lf 8043645202929371578414) (lf 44535523123217) (lf 44535523123217)) (node (lf 7718199347) (lf 8117477194329896861704) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013723795) (lf 3195253) (lf 12013723795) (lf 12013723795)) (node (lf 2007229) (lf 981868287690604568) (lf 2007229) (lf 2007229)) (node (lf 16577650899) (lf 927847081589669952) (lf 16577650899) (lf 16577650899)) (node (lf 16712016057) (lf 945837291111579668) (lf 16712016057) (lf 16712016057))) (node (node (lf 12550643867) (lf 878307490923020316) (lf 12550643867) (lf 12550643867)) (node (lf 1423205656265465884) (lf 1080949679992406044) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 2105565) (lf 8855419057754612645974) (lf 2105565) (lf 2105565)) (node (lf 2105535) (lf 909834888277475370) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409392645) (lf 3244331) (lf 8707800052675719594040) (lf 1409392645)) (node (lf 352291) (lf 1135023667417153620) (lf 352291) (lf 352291)) (node (lf 129207314800843) (lf 105557948629032) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554573168874) (lf 6789149491433807593480) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5301985295) (lf 3195219) (lf 9003074068540780544074) (lf 5301985295)) (node (lf 855780147877691534) (lf 864770298124697616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 63228026216531) (lf 9150666020136072118318) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936103172250681428) (lf 8117234002149041668108) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14295408787) (lf 3416479) (lf 14295408787) (lf 14295408787)) (node (lf 135801968418983) (lf 9150404799263056248856) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398212635) (lf 9298113881832055013440) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250171) (lf 1062957274131955732) (lf 16846250171) (lf 16846250171))) (node (node (lf 85835946946058649289785356) (lf 117660831105064) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548445) (lf 9150404801462079504412) (lf 1548445) (lf 1548445)) (node (lf 133056612319426) (lf 127556167467103) (lf 133056612319426) (lf 133056612319426)) (node (lf 17249050865) (lf 107764488011824) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13745036271623) (lf 3359031) (lf 8560199080687033729084) (lf 13745036271623)) (node (lf 31339370061863) (lf 6715299469142098378768) (lf 31339370061863) (lf 31339370061863)) (node (lf 7315628045) (lf 963883575726948392) (lf 7315628045) (lf 7315628045)) (node (lf 16040911023) (lf 1062924286098276360) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361882121) (lf 3473755) (lf 44531361882121) (lf 44531361882121)) (node (lf 11216124826914795094032) (lf 7896134284241535614992) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1744981) (lf 7896134305132256542774) (lf 1744981) (lf 1744981)) (node (lf 7986896983) (lf 6936804511016068513804) (lf 7986896983) (lf 7986896983))) (node (node (lf 14429642887) (lf 878287698908119056) (lf 14429642887) (lf 14429642887)) (node (lf 66524279021593) (lf 963853888912949272) (lf 66524279021593) (lf 66524279021593)) (node (lf 1126020867820241098) (lf 981901273039798344) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139105067245789) (lf 882803394639970342) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506840682637) (lf 878304194132918326) (lf 121506840682637) (lf 121506840682637)) (node (lf 96718788228421268288241712) (lf 981870486714122268) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577781927) (lf 107763548807210) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 108864805060656) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10201669766) (lf 3473729) (lf 1044946177378549834) (lf 10201669766)) (node (lf 10994736881380117200906) (lf 7822122127965194256400) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912858267791) (lf 1135026961187029032) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192107241) (lf 7674692286165279014920) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114909770817673) (lf 3260777) (lf 114909770817673) (lf 114909770817673)) (node (lf 12685090995) (lf 6862891440528599253016) (lf 12685090995) (lf 12685090995)) (node (lf 16443482325) (lf 9298023806540972556346) (lf 16443482325) (lf 16443482325)) (node (lf 66528306077753) (lf 1098986070614114316) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416393367) (lf 878297595049787416) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 8855401009271242670104) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492372788973043740) (lf 8855392031758801862734) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872513899808129212) (lf 1098986072358944806) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 778267) (lf 1080971125435793466) (lf 778267) (lf 778267)) (node (lf 1663171) (lf 9150666010240467468316) (lf 1663171) (lf 1663171)) (node (lf 136355549880550) (lf 111063828521034) (lf 136355549880550) (lf 136355549880550)) (node (lf 3522833) (lf 1099008059235991600) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 155659) (lf 3440927) (lf 9002857885863061717048) (lf 155659)) (node (lf 4362346513) (lf 138551552344136) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575395639430) (lf 1080963973643681832) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 630578717843881992) (lf 15772246187) (lf 15772246187))) (node (node (lf 1946263557) (lf 3490125) (lf 8117477228414757322822) (lf 1946263557)) (node (lf 26941189349415) (lf 7822203192758487072784) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583965201) (lf 954858784151896110) (lf 7583965201) (lf 7583965201)) (node (lf 16443662515) (lf 8560226073697495678984) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 3252619) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 7084333434206809341976) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 1080969471201968192) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615723) (lf 7674647256766074994708) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550627467) (lf 963877533110681628) (lf 12550627467) (lf 12550627467)) (node (lf 1548475) (lf 7084333436405832597532) (lf 1548475) (lf 1548475)) (node (lf 1712289) (lf 9298239994716249522262) (lf 1712289) (lf 1712289)) (node (lf 2023663) (lf 1044942877098836010) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4765048839) (lf 3359023) (lf 8707908139066776682552) (lf 4765048839)) (node (lf 30239724199943) (lf 1135024766928781398) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053955576127045770) (lf 981890277923356712) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211023) (lf 8560036922513145774088) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892722831) (lf 3391829) (lf 8707854110164899299410) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 8043645186436697161744) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020455122562727954) (lf 864791188845625398) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028083) (lf 8117315066942334484492) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 954848893111279762) (lf 3539325) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 9076653869361651826838) (lf 8043618169236979400728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 9298122889031309770816) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084845) (lf 8117477200926966628372) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663780156267462668) (lf 138551552344104) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532543) (lf 8855274910680699322396) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 107761267105800) (lf 1892455) (lf 1892455)) (node (lf 2105593) (lf 945857082320945200) (lf 2105593) (lf 2105593)))) (node (node (node (lf 22541666230281) (lf 3359035) (lf 8707854098070271393852) (lf 22541666230281)) (node (lf 57728185999399) (lf 7600743184681767469072) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 1135020364117164072) (lf 1695823) (lf 1695823)) (node (lf 62129856913457) (lf 8707664918298619166728) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 82208726765350394861289480) (lf 3293533) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11289920813158002606098) (lf 8855391997673941401616) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327672045589) (lf 8043744286519220420662) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 9002839847275296391180) (lf 16712130775) (lf 16712130775))) (node (node (lf 13745439023113) (lf 878304191582781456) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297241) (lf 1134990677303164952) (lf 136901614297241) (lf 136901614297241)) (node (lf 1126020317460381850) (lf 981902372551442504) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304224719085) (lf 882808892198191142) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6936696433977169445004) (lf 954870335600754742) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557171361) (lf 7822347314543632957468) (lf 106115557171361) (lf 106115557171361)) (node (lf 66528037642343) (lf 13154115632) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211529) (lf 120959433146416) (lf 3211529) (lf 3211529)))) (node (node (node (lf 5033271307) (lf 3162439) (lf 990906280384888912) (lf 5033271307)) (node (lf 12550758539) (lf 9297861653864642740240) (lf 12550758539) (lf 12550758539)) (node (lf 131405532717199) (lf 6863008546213539004462) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057856721) (lf 891820487486259208) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 936836693155233932) (lf 3244397) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1548467) (lf 7822122132363240767512) (lf 1548467) (lf 1548467)) (node (lf 16443416725) (lf 1080966172667084858) (lf 16443416725) (lf 16443416725)) (node (lf 13872528070710259417144) (lf 8117504218126684389388) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12416393365) (lf 107212584845336) (lf 12416393365) (lf 12416393365)) (node (lf 7010609527555859234970) (lf 9150666008041444212760) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766869) (lf 8855401038958056620110) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056887) (lf 8707854085975643488294) (lf 1056887) (lf 1056887))) (node (node (lf 1319067) (lf 927848738507571264) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 837765192095219752) (lf 1630279) (lf 1630279)) (node (lf 16644964585) (lf 115461875032146) (lf 16644964585) (lf 16644964585)) (node (lf 3277077) (lf 909834888814346290) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 945863686236028984) (lf 1204359)) (node (lf 1319069) (lf 1080977173353726030) (lf 1319069) (lf 1319069)) (node (lf 57729259986953) (lf 102259413696552) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584194661) (lf 8117197971152999383048) (lf 7584194661) (lf 7584194661))) (node (node (lf 10537246859) (lf 3440975) (lf 9003074066341757288518) (lf 10537246859)) (node (lf 25841409253391) (lf 9297942718657935556624) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448465) (lf 8855364992568851546158) (lf 14027448465) (lf 14027448465)) (node (lf 16846315699) (lf 8560235080896750436360) (lf 16846315699) (lf 16846315699))) (node (node (lf 46730922074117) (lf 3449251) (lf 46730922074117) (lf 46730922074117)) (node (lf 65424633258023) (lf 9297942723055982067736) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761433) (lf 7896134310629814681664) (lf 1761433) (lf 1761433)) (node (lf 8255135803) (lf 8117414150532183326740) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 1135014318951071772) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 8855220867485170778140) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 105013293342740) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 8707800044979138199594) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355786375) (lf 3244337) (lf 909834889485434940) (lf 13355786375)) (node (lf 127005875364007) (lf 1117012567442522202) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315529803) (lf 113254932742184) (lf 7315529803) (lf 7315529803)) (node (lf 7449731119) (lf 801715503818473480) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706439) (lf 3408215) (lf 13892706439) (lf 13892706439)) (node (lf 35737416622097) (lf 927820693310603280) (lf 35737416622097) (lf 35737416622097)) (node (lf 120410819158163) (lf 9150449851752004452406) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662549) (lf 846753699786522636) (lf 16443662549) (lf 16443662549))) (node (node (lf 5838921751) (lf 3441023) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558553) (lf 7600923333064909127704) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439131) (lf 9298276011418640646208) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366077) (lf 8707908119275567382548) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572230805) (lf 107214061240366) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581247) (lf 7600923335263932383260) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 990868890211549196) (lf 6912794663) (lf 6912794663)) (node (lf 2105537) (lf 1098979471933243440) (lf 2105537) (lf 2105537)))) (node (node (node (lf 79790579942186610048679940) (lf 3178813) (lf 945864786552963142) (lf 79790579942186610048679940)) (node (lf 57727649128457) (lf 8855121781696298680336) (lf 57727649128457) (lf 57727649128457)) (node (lf 61028197523471) (lf 1117009263874179112) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722499121) (lf 7453313342881852227592) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 82209907429036952849072136) (lf 3162467) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16308953267) (lf 9150548910053085855760) (lf 16308953267) (lf 16308953267)) (node (lf 14295916741) (lf 9150566945342316298294) (lf 14295916741) (lf 14295916741)) (node (lf 16577781975) (lf 8560136003903971360780) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330320810210796666888) (lf 954870333050617872) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 136902151184537) (lf 8855364980474223640600) (lf 136902151184537) (lf 136902151184537)) (node (lf 51133398294557) (lf 1080983764853276744) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224653501) (lf 8117414160427787976742) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8117414155484147122316) (lf 1116999922186387510) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151776) (lf 8043735265026314502172) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66528037642281) (lf 107764958822456) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178765) (lf 990902974870536240) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10403029131) (lf 3293511) (lf 990907379896516690) (lf 10403029131)) (node (lf 1548459) (lf 864770297587630096) (lf 1548459) (lf 1548459)) (node (lf 1071971074416656526) (lf 837765193034842158) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1153054011731837160) (lf 990899679288590344) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1812111379) (lf 3375473) (lf 1812111379) (lf 1812111379)) (node (lf 16443138197) (lf 783709901133512728) (lf 16443138197) (lf 16443138197)) (node (lf 1761367) (lf 9298113878533520130106) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 882796796362145812) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6789122479188201341064) (lf 981891931351760920) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9224227823600260169882) (lf 819740897712603164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832803997) (lf 9298276019115222040654) (lf 14832803997) (lf 14832803997)) (node (lf 1007727) (lf 990885382684278826) (lf 1007727) (lf 1007727))) (node (node (lf 1269911) (lf 1080971125838446656) (lf 1269911) (lf 1269911)) (node (lf 98531217821735768226848834) (lf 954858784151683112) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315742763) (lf 129755526299711) (lf 7315742763) (lf 7315742763)) (node (lf 3408153) (lf 1044942877635706930) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597587) (lf 3326247) (lf 1098986073566904376) (lf 1597587)) (node (lf 12953329809) (lf 981901280086278228) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 981886979388424232) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 882786899952041992) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140973579) (lf 3178833) (lf 9002947967751213940810) (lf 1140973579)) (node (lf 91277957943850287122137102) (lf 7084387473004291375120) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728595) (lf 9150539919346505515054) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 9003056017858387312648) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957927) (lf 7600878297068635340824) (lf 101717107957927) (lf 101717107957927)) (node (lf 136353804877976) (lf 7896161332227578953792) (lf 136353804877976) (lf 136353804877976)) (node (lf 16980598971) (lf 936856484565352468) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537050976269) (lf 107215269134376) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980123837) (lf 819740898920677404) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 105015977697340) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 107764085309488) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355901063) (lf 3227955) (lf 1044942878306795580) (lf 13355901063)) (node (lf 126456052433063) (lf 1135043458626453624) (lf 126456052433063) (lf 126456052433063)) (node (lf 7315480589) (lf 131948912115752) (lf 7315480589) (lf 7315480589)) (node (lf 16175194287) (lf 891787497708060680) (lf 16175194287) (lf 16175194287))) (node (node (lf 26939175854093) (lf 3539287) (lf 26939175854093) (lf 26939175854093)) (node (lf 62126769446953) (lf 1080943082922901520) (lf 62126769446953) (lf 62126769446953)) (node (lf 8043744303020015894674) (lf 981884780365283382) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135043461982863572) (lf 990868890009862156) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14429659287) (lf 107215269134371) (lf 14429659287) (lf 14429659287)) (node (lf 66524279136281) (lf 9150449835259330035736) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855819) (lf 1080977167783411784) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 846767993437683750) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521223348365) (lf 981891932828155950) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 9150449837458353291292) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 1062930883168428052) (lf 15638257831) (lf 15638257831)) (node (lf 3219847) (lf 990895278289027120) (lf 3219847) (lf 3219847)))) (node (node (node (lf 84122371432583) (lf 3350935) (lf 1098987173883838534) (lf 84122371432583)) (node (lf 32438747488267) (lf 6420169578360718196752) (lf 32438747488267) (lf 32438747488267)) (node (lf 114912858300615) (lf 1117010363385823272) (lf 114912858300615) (lf 114912858300615)) (node (lf 111225344864161882050265136) (lf 8707691939896383438856) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 114908697059465) (lf 3309923) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816619585683) (lf 9298239956233342550032) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510330785941) (lf 7822284280641524072506) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 945863683283238924) (lf 2039929) (lf 2039929))) (node (node (lf 10330428900450345582600) (lf 1116999919636250640) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33539064487963) (lf 8855392002071987912728) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389369941) (lf 1135039055815114824) (lf 8389369941) (lf 8389369941)) (node (lf 139104127525053) (lf 945863685028069414) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 270351) (lf 927848738104918074) (lf 270351) (lf 270351)) (node (lf 614467) (lf 8855401011470265925660) (lf 614467) (lf 614467)) (node (lf 108807751488355205487820840) (lf 936852082962071612) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408145) (lf 1062964968028782640) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13624270987) (lf 3457353) (lf 1044956072983199836) (lf 13624270987)) (node (lf 15906349227) (lf 963849490866176016) (lf 15906349227) (lf 15906349227)) (node (lf 5436465225) (lf 864786790799114286) (lf 5436465225) (lf 5436465225)) (node (lf 1153054011597586640) (lf 7453376393276635529224) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 1515669) (lf 83567715876888) (lf 1515669) (lf 1515669)) (node (lf 12618104422856248672278) (lf 9150566947541339553850) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114361) (lf 846758097833033748) (lf 16712114361) (lf 16712114361))) (node (node (lf 3959644179) (lf 107212853018652) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860061) (lf 927827290380107804) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 9150566961834990714964) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 882806693443338282) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564823) (lf 116561319460936) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768159698950) (lf 1116988373152940072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 134153572876383) (lf 16040960235) (lf 16040960235)) (node (lf 3522841) (lf 8707809056576439468082) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 286725) (lf 3490077) (lf 8117414170323392626744) (lf 286725)) (node (lf 4362346525) (lf 131954482479176) (lf 4362346525) (lf 4362346525)) (node (lf 1035945575865442498) (lf 954863182198259752) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943787) (lf 1044956066809110620) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 3375437) (lf 1099008064604766316) (lf 1155085)) (node (lf 15906349197) (lf 6862972500923845558288) (lf 15906349197) (lf 15906349197)) (node (lf 62127843434513) (lf 8855301942174068244526) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577896691) (lf 8560199052099731406856) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 3228021) (lf 14161207443) (lf 14161207443)) (node (lf 16443220117) (lf 1080947480969150488) (lf 16443220117) (lf 16443220117)) (node (lf 14430134423) (lf 954868679756546112) (lf 14430134423) (lf 14430134423)) (node (lf 9445854497302812360888) (lf 990873288056373268) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698127515) (lf 107212853280796) (lf 14698127515) (lf 14698127515)) (node (lf 12953559227) (lf 1116978477548240924) (lf 12953559227) (lf 12953559227)) (node (lf 1810593) (lf 9150566962934502342742) (lf 1810593) (lf 1810593)) (node (lf 2056439) (lf 936856486041747498) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1105927) (lf 3260715) (lf 8560280143281303289912) (lf 1105927)) (node (lf 417827) (lf 981902379597906006) (lf 417827) (lf 417827)) (node (lf 120410416439435) (lf 927847081589604392) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 6936723444023752441864) (lf 1957999) (lf 1957999))) (node (node (lf 9731956875) (lf 3277139) (lf 8707809073069113884752) (lf 9731956875)) (node (lf 1071961176664260774) (lf 7600923328666862616592) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438020456222141603906) (lf 9298239972726016966702) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724918087124272316500) (lf 8559955859918876213260) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10537345173) (lf 3441021) (lf 10537345173) (lf 10537345173)) (node (lf 7010591510958326464662) (lf 9297978751853001097240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033349713947) (lf 8043744292016778559552) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846119099) (lf 1098986071150985236) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127537679366701088780) (lf 119859854393384) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 2072765) (lf 837755297430192156) (lf 2072765) (lf 2072765)) (node (lf 7315726437) (lf 105012487651336) (lf 7315726437) (lf 7315726437)) (node (lf 2105597) (lf 891813885987192880) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40133315338247) (lf 3424567) (lf 8560226102284798001212) (lf 40133315338247)) (node (lf 26940786663433) (lf 6862873421732043227152) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495254456089575498) (lf 981897974504865832) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 16040714415) (lf 1098953083654111240) (lf 16040714415) (lf 16040714415))) (node (node (lf 44533509398541) (lf 3490139) (lf 44533509398541) (lf 44533509398541)) (node (lf 11216124835161333628944) (lf 8855364976076177129488) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 64327672045651) (lf 9150512902146787754038) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 882806691430072332) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 107212047712272) (lf 14429905047) (lf 14429905047)) (node (lf 12953526455) (lf 981868287690866712) (lf 12953526455) (lf 12953526455)) (node (lf 990912328639266970) (lf 1080980466318344264) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 139105067245757) (lf 6936804525309719674918) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121508719763613) (lf 878307492667850806) (lf 121508719763613) (lf 121508719763613)) (node (lf 96718788228421268288241696) (lf 1080949679992668188) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 1098971775352168490) (lf 15503777959) (lf 15503777959)) (node (lf 3326211) (lf 111063828348976) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10201727113) (lf 3506497) (lf 1062960575888064586) (lf 10201727113)) (node (lf 12550791339) (lf 7895909104260166680592) (lf 12550791339) (lf 12550791339)) (node (lf 131405666967695) (lf 1117024657037197352) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192107217) (lf 8117414143935113560072) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 720655664502898824) (lf 3309929) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515699) (lf 7084252369413516525592) (lf 1515699) (lf 1515699)) (node (lf 14832803989) (lf 954865381221662778) (lf 14832803989) (lf 14832803989)) (node (lf 13872528070710259515496) (lf 8117459182130410602508) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 88520954912905) (lf 878301993096364056) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001260109995) (lf 8855419023669752184856) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853205) (lf 9150539936938691559502) (lf 14832853205) (lf 14832853205)) (node (lf 9335178535360133824700) (lf 8560181054193896308774) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 188431) (lf 1116999922454822970) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 9298239962830412316700) (lf 1728707) (lf 1728707)) (node (lf 136355549880550) (lf 114362363281471) (lf 136355549880550) (lf 136355549880550)) (node (lf 3178773) (lf 882808893003497522) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548875) (lf 3473695) (lf 891820490707484728) (lf 548875)) (node (lf 10805813401) (lf 954876383787122766) (lf 10805813401) (lf 10805813401)) (node (lf 8486466157489704943750) (lf 1116992771199516712) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 6789032397843495747592) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887580933094851559428) (lf 3539277) (lf 8117504250012521594950) (lf 9887580933094851559428)) (node (lf 26941189349391) (lf 7895990169053459496976) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843385361) (lf 1080959575597318190) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880275) (lf 8707800026287440527368) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 3375481) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 783709902878392344) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108003719927611542) (lf 1116998268757803072) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389615707) (lf 882806691966943252) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111115) (lf 981891931620196380) (lf 14698111115) (lf 14698111115)) (node (lf 12685107357) (lf 783712101901647900) (lf 12685107357) (lf 12685107357)) (node (lf 140752254009504) (lf 9150666044325327929434) (lf 140752254009504) (lf 140752254009504)) (node (lf 2023615) (lf 1062957275608350762) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9597689991) (lf 3440943) (lf 9003056044246666379320) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 1080983770423492698) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173196812426) (lf 1080969471201902632) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584210991) (lf 9002758780282980319240) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 3424597) (lf 8707908158857985982556) (lf 11745222795)) (node (lf 35737416622121) (lf 8855301925681393827856) (lf 35737416622121) (lf 35737416622121)) (node (lf 102158438020456222074355730) (lf 7822284278442500816950) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712114419) (lf 8560036924712169029644) (lf 16712114419) (lf 16712114419))) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9150422813661565763608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825607806998102042) (lf 8855419045659984740416) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 68727732084797) (lf 8560226080294565445652) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 85837127663781805736230924) (lf 878301994572759086) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516155) (lf 9150422815860589019164) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 107761535279116) (lf 7986815079) (lf 7986815079)) (node (lf 17249018049) (lf 990893079265738800) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 40133852274697) (lf 3391803) (lf 8707908141265799938108) (lf 40133852274697)) (node (lf 57727112241161) (lf 7822104113566684741648) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523139655) (lf 963886874261880872) (lf 44535523139655) (lf 44535523139655)) (node (lf 70926084186217) (lf 6936804508817045258248) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 82209907356971112272592904) (lf 3342685) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11289920815357025861650) (lf 9150539902853831098384) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1531287651155091538) (lf 8855401025763917086774) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16712130743) (lf 882808890453360652) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619751945) (lf 878307490117713936) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526425) (lf 7822347312344609701912) (lf 12953526425) (lf 12953526425)) (node (lf 1810525) (lf 1080981565829988424) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 7305757421183091310630) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117288054694580748428) (lf 963877534855512118) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 869299194305118368) (lf 7896134290838605381660) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66527500754985) (lf 114355585286192) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227913) (lf 127556503011376) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2885902347) (lf 3211591) (lf 1044949475913433168) (lf 2885902347)) (node (lf 15772115115) (lf 783705503087001616) (lf 15772115115) (lf 15772115115)) (node (lf 131405532684431) (lf 7084369475098456277038) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419347153) (lf 909834885995773960) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 936836693155233928) (lf 3260781) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16443220147) (lf 8855139800492854706200) (lf 16443220147) (lf 16443220147)) (node (lf 134705007206597) (lf 1116994970222919738) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872528070710125199416) (lf 8707800028486463782924) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10805780617) (lf 927848735823216664) (lf 10805780617) (lf 10805780617)) (node (lf 9224227824150620029098) (lf 9298239960631389061144) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733455517) (lf 9150548944137946316878) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056879) (lf 9003056034351061729318) (lf 1056879) (lf 1056879))) (node (node (lf 1319063) (lf 954870336271843392) (lf 1319063) (lf 1319063)) (node (lf 47834058006599) (lf 864786790262095912) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925227) (lf 120959433171036) (lf 1925227) (lf 1925227)) (node (lf 3293461) (lf 936856486578618418) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597575) (lf 3211559) (lf 990899682509815864) (lf 1597575)) (node (lf 10805780625) (lf 1117005970372755534) (lf 10805780625) (lf 10805780625)) (node (lf 57729796874249) (lf 927843783054671912) (lf 57729796874249) (lf 57729796874249)) (node (lf 8389533805) (lf 6124985639985762959368) (lf 8389533805) (lf 8389533805))) (node (node (lf 10537279629) (lf 3457359) (lf 7748569370736682729546) (lf 10537279629)) (node (lf 91276186993368266130636814) (lf 7084369458605781860368) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 132505178595473) (lf 9150512897748741242926) (lf 132505178595473) (lf 132505178595473)) (node (lf 16309182643) (lf 8560280116893024223240) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182728842672787832836) (lf 3473785) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93694038668630720082395158) (lf 6863008534118911098904) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2040021) (lf 8855365002464456196160) (lf 2040021) (lf 2040021)) (node (lf 16980599027) (lf 8560136008302017871892) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537051025429) (lf 107214061027368) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100906021021) (lf 9150368772665060474908) (lf 139100906021021) (lf 139100906021021)) (node (lf 106994141370981130044981282) (lf 105014769737770) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 8707854088174666743850) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208351879) (lf 3260721) (lf 936856487249707068) (lf 11208351879)) (node (lf 127005338427527) (lf 1135026965952036954) (lf 127005338427527) (lf 127005338427527)) (node (lf 5436432397) (lf 116553870278696) (lf 5436432397) (lf 5436432397)) (node (lf 16175194347) (lf 828737101985349640) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892968591) (lf 3424599) (lf 13892968591) (lf 13892968591)) (node (lf 62126769446959) (lf 954842291477479440) (lf 62126769446959) (lf 62126769446959)) (node (lf 133604958691475) (lf 9298023804341949300790) (lf 133604958691475) (lf 133604958691475)) (node (lf 16980582645) (lf 107761535156236) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893331) (lf 3473791) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023607) (lf 7822284261949826400280) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139083) (lf 954876376337989704) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329235005) (lf 882798996593393702) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914386186381) (lf 927848737299611694) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564859) (lf 7822284264148849655836) (lf 1564859) (lf 1564859)) (node (lf 16040927463) (lf 107764958527508) (lf 16040927463) (lf 16040927463)) (node (lf 3162371) (lf 107764756480048) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760533807327459983364) (lf 3244349) (lf 990900782826750022) (lf 79791760533807327459983364)) (node (lf 57728185999369) (lf 9150269686876188377104) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929465414) (lf 1135023662652096552) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129454063665) (lf 7674674271766769500168) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 82209907429036952849055752) (lf 3195235) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12550824083) (lf 9298122862643030704144) (lf 12550824083) (lf 12550824083)) (node (lf 16443416787) (lf 9150666024534118629430) (lf 16443416787) (lf 16443416787)) (node (lf 16577781943) (lf 891820487754694668) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428900450345598996) (lf 963877532305375248) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1116998273120780440) (lf 9150512885654113337368) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 8389369947) (lf 1117012562409111624) (lf 8389369947) (lf 8389369947)) (node (lf 139104664527069) (lf 8560136018197622521894) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117414157133615890572) (lf 1135014320695902262) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1153027620231119008) (lf 8855392004271011168284) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129453998121) (lf 107764488331320) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195149) (lf 1098989367538040880) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11476770955) (lf 3342663) (lf 1044950575425060946) (lf 11476770955)) (node (lf 1400973) (lf 79169669365776) (lf 1400973) (lf 1400973)) (node (lf 1071971074416623758) (lf 7822257252446690033710) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1085498367919587536) (lf 1044942874817134600) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3422724115) (lf 3408241) (lf 3422724115) (lf 3422724115)) (node (lf 1548473) (lf 819738698689347608) (lf 1548473) (lf 1548473)) (node (lf 65426781003799) (lf 8043744288718243676218) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712130745) (lf 8117315071340380995604) (lf 16712130745) (lf 16712130745))) (node (node (lf 1269787) (lf 1080971123154092056) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 837755296490520604) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 8043744303011894837332) (lf 16980353181) (lf 16980353181)) (node (lf 1007711) (lf 1062942977795948586) (lf 1007711) (lf 1007711))) (node (node (lf 1269903) (lf 1116999922857476160) (lf 1269903) (lf 1269903)) (node (lf 98530627489893313900199942) (lf 963865983540641832) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960523) (lf 129755526979692) (lf 7449960523) (lf 7449960523)) (node (lf 3424537) (lf 1062957276145221682) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 106662426919046) (lf 3424553) (lf 7674755362948341383224) (lf 106662426919046)) (node (lf 1319057) (lf 1080980466318344227) (lf 1319057) (lf 1319057)) (node (lf 6107553867) (lf 1080966172666970152) (lf 6107553867) (lf 6107553867)) (node (lf 16175177963) (lf 7674512142180183867400) (lf 16175177963) (lf 16175177963))) (node (node (lf 1140973575) (lf 3211601) (lf 8117513259410799607882) (lf 1140973575)) (node (lf 96218744414351) (lf 837748700360425488) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033618231379) (lf 9298113871936450363438) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306159701) (lf 666609713886167052) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268876947) (lf 3219847) (lf 10268876947) (lf 10268876947)) (node (lf 101717107859607) (lf 7822239225953552613400) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 8043735284817523802176) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 945863683820109844) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 13086818344) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559197) (lf 7822239228152575868956) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 13154902111) (lf 1990891) (lf 1990891)) (node (lf 8658034753) (lf 990889780730806320) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13356032135) (lf 3277107) (lf 1062957276816310332) (lf 13356032135)) (node (lf 126455515504774) (lf 5756068777307456864272) (lf 126455515504774) (lf 126455515504774)) (node (lf 7315628113) (lf 136347495497768) (lf 7315628113) (lf 7315628113)) (node (lf 16040943823) (lf 945830694041813000) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361898509) (lf 3359067) (lf 44531361898509) (lf 44531361898509)) (node (lf 62125695639569) (lf 1116971880478736400) (lf 62125695639569) (lf 62125695639569)) (node (lf 8929188018558074372242) (lf 1080963973643829302) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 1044912086343614476) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 13086818339) (lf 12282159251) (lf 12282159251)) (node (lf 35737953443865) (lf 9298023787849274884120) (lf 35737953443865) (lf 35737953443865)) (node (lf 120410684874907) (lf 1117005965339246664) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672121417788) (lf 107763279986726) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914654638229) (lf 1080971124630487086) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738222010417) (lf 927827290380369948) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911047) (lf 107764958674982) (lf 16040911047) (lf 16040911047)) (node (lf 3260675) (lf 1044938474622779440) (lf 3260675) (lf 3260675)))) (node (node (node (lf 83572548509830) (lf 3375425) (lf 936859786321461322) (lf 83572548509830)) (node (lf 10994520702000933650442) (lf 6862891436130552741904) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 131405666967755) (lf 1135024762163740712) (lf 131405666967755) (lf 131405666967755)) (node (lf 111225898279995991998988336) (lf 9002839845076273135624) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 88520417976457) (lf 3342691) (lf 88520417976457) (lf 88520417976457)) (node (lf 133602945163411) (lf 9298275985030361579536) (lf 133602945163411) (lf 133602945163411)) (node (lf 117112149942421) (lf 7896071256936496496698) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528440393833) (lf 990899679557025804) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84122774184073) (lf 1135014318145765392) (lf 84122774184073) (lf 84122774184073)) (node (lf 67624059232307) (lf 9150539907251877609496) (lf 67624059232307) (lf 67624059232307)) (node (lf 6241820701) (lf 1135043453861691464) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513900345131228) (lf 990899681301856294) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 778273) (lf 954870335869190202) (lf 778273) (lf 778273)) (node (lf 680003) (lf 9298122869240100470812) (lf 680003) (lf 680003)) (node (lf 108807456308923179341512744) (lf 108864806051910) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440913) (lf 1098993765584617520) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11476885643) (lf 3490121) (lf 1062970471492714588) (lf 11476885643)) (node (lf 15906201741) (lf 981863889644093456) (lf 15906201741) (lf 15906201741)) (node (lf 7583965263) (lf 7600923345159537033262) (lf 7583965263) (lf 7583965263)) (node (lf 1990771) (lf 7674737322161552801800) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 3506545) (lf 10403094675) (lf 10403094675)) (node (lf 2007225) (lf 927825091356852248) (lf 2007225) (lf 2007225)) (node (lf 12618104422856248573974) (lf 9298140900131284402234) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018089) (lf 107762072027156) (lf 17249018089) (lf 17249018089))) (node (node (lf 6107389979) (lf 878297595318222876) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311901) (lf 954848888546983964) (lf 68723839311901) (lf 68723839311901)) (node (lf 778327) (lf 9298140914424935563348) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 882808892466626602) (lf 2105595) (lf 2105595))) (node (node (lf 1564815) (lf 117660831105096) (lf 1564815) (lf 1564815)) (node (lf 127008023109831) (lf 1135002771930857512) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 1062960575552520266) (lf 16846266603) (lf 16846266603)) (node (lf 3375389) (lf 8560280139982768406578) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90119) (lf 3522845) (lf 8560136028093227171896) (lf 90119)) (node (lf 2214797329) (lf 136352529055816) (lf 2214797329) (lf 2214797329)) (node (lf 963883583311200390) (lf 963870381587218472) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846250187) (lf 1062970465587028060) (lf 16846250187) (lf 16846250187))) (node (node (lf 1946263563) (lf 3391821) (lf 7674755370644922777670) (lf 1946263563)) (node (lf 129754989936780) (lf 7084333429808762830864) (lf 129754989936780) (lf 129754989936780)) (node (lf 7583965257) (lf 9150449847353957941294) (lf 7583965257) (lf 7583965257)) (node (lf 16846332147) (lf 7748569334452799012872) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013756563) (lf 3277173) (lf 12013756563) (lf 12013756563)) (node (lf 2007189) (lf 1116976278524985368) (lf 2007189) (lf 2007189)) (node (lf 16577650887) (lf 963875879145504832) (lf 16577650887) (lf 16577650887)) (node (lf 2056315) (lf 1044916484390125588) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 927848736091652124) (lf 12550627475) (lf 12550627475)) (node (lf 12953559227) (lf 1134992876326158364) (lf 12953559227) (lf 12953559227)) (node (lf 14832771233) (lf 9298140915524447191126) (lf 14832771233) (lf 14832771233)) (node (lf 2056431) (lf 945863685296504874) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617319431) (lf 3309867) (lf 8707854095871248138296) (lf 2617319431)) (node (lf 1368103) (lf 1080981571400237142) (lf 1368103) (lf 1368103)) (node (lf 1053962173398212802) (lf 954868679756480552) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211051) (lf 882796795556839432) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731956871) (lf 3293523) (lf 8707908152260916215888) (lf 9731956871)) (node (lf 1071961176664260750) (lf 7822284257551779889168) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102157552558725185994768402) (lf 9298276001523035996206) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936101522781798484) (lf 6789149493632830849036) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14295441557) (lf 3473789) (lf 14295441557) (lf 14295441557)) (node (lf 9076653869361651925158) (lf 7084387477402337886232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961290) (lf 8855401031261475225664) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9298289549712696230074) (lf 8117459186528457113620) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280084) (lf 131954482479144) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 7822257242551085383708) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 860288693024784392) (lf 7852597349) (lf 7852597349)) (node (lf 17249050817) (lf 909828284765110320) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 22541666164743) (lf 3506487) (lf 8707800054874742849596) (lf 22541666164743)) (node (lf 57727649128487) (lf 7084234350616960499728) (lf 57727649128487) (lf 57727649128487)) (node (lf 1495245659191197708) (lf 1080977167783411752) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 8855513644349823500462) (lf 882803392626704392) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 26940249612297) (lf 3539291) (lf 26940249612297) (lf 26940249612297)) (node (lf 1466419) (lf 7896161305839299887120) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 8855392018564662329398) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 7674674273965792755724) (lf 16712130803) (lf 16712130803))) (node (node (lf 7896026202252887867526) (lf 878297594512916496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 1080947480969412632) (lf 12416639129) (lf 12416639129)) (node (lf 1126020867820241050) (lf 1117009263874179144) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 139105067180253) (lf 882806693174902822) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572181645) (lf 107214598111286) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268288176160) (lf 1116978477548503068) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9076870068535266164902) (lf 105015708942384) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 114362363281456) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138699) (lf 3522881) (lf 1098989372907094090) (lf 1138699)) (node (lf 11745452171) (lf 8043483056850111528976) (lf 11745452171) (lf 11745452171)) (node (lf 131405532717255) (lf 1135039055815114792) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192074449) (lf 8560136001704948105224) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7674566190327676371080) (lf 3178861) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416606357) (lf 702645109585575960) (lf 12416606357) (lf 12416606357)) (node (lf 16443416773) (lf 963872580610621498) (lf 16443416773) (lf 16443416773)) (node (lf 13872528070710259515448) (lf 7674755338759085572108) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10805780629) (lf 878304192119652376) (lf 10805780629) (lf 10805780629)) (node (lf 138001260109979) (lf 9150566928849641881624) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353243) (lf 9298113889528636407886) (lf 16980353243) (lf 16980353243)) (node (lf 9445872510601273245884) (lf 8560199068592405823526) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 778263) (lf 1135014320964337722) (lf 778263) (lf 778263)) (node (lf 1614018) (lf 9298275991627431346204) (lf 1614018) (lf 1614018)) (node (lf 16108036326) (lf 114362364190800) (lf 16108036326) (lf 16108036326)) (node (lf 3195157) (lf 8707709977384637136946) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 909834889216999480) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 963883583041880142) (lf 10805813393) (lf 10805813393)) (node (lf 57729796874311) (lf 1135007169977434152) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 6936606350433440595976) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720907) (lf 3359055) (lf 8560235114981610897478) (lf 86321394720907)) (node (lf 61026184060971) (lf 8855220860888101011472) (lf 61026184060971) (lf 61026184060971)) (node (lf 12396716465226540187664) (lf 1135002771931070510) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577880243) (lf 9002947931467330224136) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 3408249) (lf 1220629) (lf 1220629)) (node (lf 31339772796951) (lf 7822203197156533583896) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761493) (lf 1135012667535720512) (lf 1761493) (lf 1761493)) (node (lf 8389615675) (lf 8560117993903508357140) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698373275) (lf 1080971123422527516) (lf 14698373275) (lf 14698373275)) (node (lf 16980091067) (lf 7822203199355556839452) (lf 16980091067) (lf 16980091067)) (node (lf 942181) (lf 9298239996915272777818) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 1098986072627380266) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10134560903) (lf 3506479) (lf 9003074058645175894072) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 1117012562409111587) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058124478159274122) (lf 1116998268757737512) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960527) (lf 765686706665242632) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892706443) (lf 3539285) (lf 9003056064037875679324) (lf 13892706443)) (node (lf 26941189333009) (lf 9150449830861283524624) (lf 26941189333009) (lf 26941189333009)) (node (lf 120410953392339) (lf 8043645207327418089526) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576213) (lf 882798994848563212) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3691192343) (lf 3383707) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 9297996766251510611992) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 9150666030031676768320) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926889558077) (lf 8707800032884510294036) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 86322065875085) (lf 878304193596047406) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 9297996768450533867548) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 107764958461964) (lf 7047274567) (lf 7047274567)) (node (lf 2105585) (lf 1044936275599491120) (lf 2105585) (lf 2105585)))) (node (node (node (lf 40134926016521) (lf 3506491) (lf 909835989533933638) (lf 40134926016521)) (node (lf 31339370061833) (lf 7895891089861657165840) (lf 31339370061833) (lf 31339370061833)) (node (lf 61028331806791) (lf 981901273039798312) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722695761) (lf 882806691161636872) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 82209907429028706310520840) (lf 3318163) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 12550856883) (lf 9298113855443775946768) (lf 12550856883) (lf 12550856883)) (node (lf 1531287651155091476) (lf 9298122883533751631926) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 16577880279) (lf 7674692288364302270476) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759285257) (lf 107212047974416) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711688377) (lf 7896134288639582126104) (lf 16711688377) (lf 16711688377)) (node (lf 6241869909) (lf 1117010363385823304) (lf 6241869909) (lf 6241869909)) (node (lf 141304224719037) (lf 7453331373773036159014) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117414157133615939732) (lf 981891933365026870) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1153027620231151800) (lf 8855364982673246896156) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66527500738601) (lf 107764958773298) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293449) (lf 129755526299696) (lf 3293449) (lf 3293449)))) (node (node (node (lf 5033517067) (lf 3227975) (lf 1062963874422947920) (lf 5033517067)) (node (lf 102816082649227) (lf 819734300642836496) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071971074416656582) (lf 7822239238048180518958) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 141303419314385) (lf 936856483760046088) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 936836693155217544) (lf 3342701) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1466517) (lf 9150287705672744402968) (lf 1466517) (lf 1466517)) (node (lf 121510330671253) (lf 1135009369000837178) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130805) (lf 8560280119092047478796) (lf 16712130805) (lf 16712130805))) (node (node (lf 12416458905) (lf 954870333587488792) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029082) (lf 9298275989428408090648) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 9298122896727891165262) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 828755793683021866) (lf 1056863) (lf 1056863))) (node (node (lf 1319055) (lf 963877535526600768) (lf 1319055) (lf 1319055)) (node (lf 56630151028807) (lf 95662343831592) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449976939) (lf 127556503724136) (lf 7449976939) (lf 7449976939)) (node (lf 3326229) (lf 945863685833375794) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204363) (lf 3227943) (lf 1044942878038360120) (lf 1204363)) (node (lf 12953329817) (lf 1135020368882270286) (lf 12953329817) (lf 12953329817)) (node (lf 12101532530700077023240) (lf 954865381221548072) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 8389501029) (lf 666607514862911496) (lf 8389501029) (lf 8389501029))) (node (node (lf 85771571798154) (lf 3490127) (lf 8117504252211544850506) (lf 85771571798154)) (node (lf 91277957943850287122169894) (lf 819734301850910736) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16174948497) (lf 7896161322331974303790) (lf 16174948497) (lf 16174948497)) (node (lf 9224480056519836713138) (lf 8707854069482969071624) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981044251920580612) (lf 3506553) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407855638) (lf 7084369463003828371480) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1745049) (lf 9150512907644345892928) (lf 1745049) (lf 1745049)) (node (lf 16980599019) (lf 891820488291565588) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569883) (lf 107214597963816) (lf 51131384569883) (lf 51131384569883)) (node (lf 1581245) (lf 9297942725255005323292) (lf 1581245) (lf 1581245)) (node (lf 1925351) (lf 105015306608690) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 828760191729549360) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355835527) (lf 3162419) (lf 945863686504464444) (lf 13355835527)) (node (lf 127005875298439) (lf 1117024662070427760) (lf 127005875298439) (lf 127005875298439)) (node (lf 7315628107) (lf 117653516124200) (lf 7315628107) (lf 7315628107)) (node (lf 16175194343) (lf 846751500763267080) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842263877932630150) (lf 3473751) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695688721) (lf 963849490866438160) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605361344659) (lf 954863182198407222) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712114389) (lf 909804095509233676) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893319) (lf 3506559) (lf 10268893319) (lf 10268893319)) (node (lf 31339772715033) (lf 8043645190834743672856) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733373595) (lf 963883575726948424) (lf 121510733373595) (lf 121510733373595)) (node (lf 68726792364093) (lf 9002776811174164250662) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572230797) (lf 954870335063883822) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564855) (lf 7896071240443822080028) (lf 1564855) (lf 1564855)) (node (lf 16577798375) (lf 107762072412180) (lf 16577798375) (lf 16577798375)) (node (lf 3187075) (lf 936852081955274800) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760605864921497911300) (lf 3277117) (lf 1044943978355294278) (lf 79791760605864921497911300)) (node (lf 89464347826477860678582280) (lf 9297843639466133225488) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100949364644900102929465358) (lf 981902372551442472) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111225898279995991999184976) (lf 8117396129536604045320) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 79724190736521) (lf 3228003) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308986035) (lf 9150566924451595370512) (lf 16308986035) (lf 16308986035)) (node (lf 14295916693) (lf 864793387868880954) (lf 14295916693) (lf 14295916693)) (node (lf 16577650871) (lf 909834886264209420) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428896601853558792) (lf 981891930814890000) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1531963) (lf 9298086838244058185752) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 1135026961187029064) (lf 6241869853) (lf 6241869853)) (node (lf 139104664527037) (lf 909834888009039910) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270363) (lf 878307492936286266) (lf 270363) (lf 270363)) (node (lf 1597507) (lf 9298113862040845713436) (lf 1597507) (lf 1597507)) (node (lf 66527500509225) (lf 107764958855228) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260685) (lf 1062963868517138480) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13624254603) (lf 3375433) (lf 1062964973934575698) (lf 13624254603)) (node (lf 1941675) (lf 927820693310341136) (lf 1941675) (lf 1941675)) (node (lf 1071970524325265550) (lf 8855274920576303972398) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1153054011731837136) (lf 1062957273326649352) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5570207763) (lf 3441009) (lf 5570207763) (lf 5570207763)) (node (lf 12685090965) (lf 837753097467265048) (lf 12685090965) (lf 12685090965)) (node (lf 12618104422856248672326) (lf 9298122885732774887482) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249018101) (lf 882798995385434132) (lf 17249018101) (lf 17249018101))) (node (node (lf 3959660571) (lf 1116999920173121560) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 864776894657396764) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053717661) (lf 8855401042256591503444) (lf 139103053717661) (lf 139103053717661)) (node (lf 974959) (lf 1098971775351783466) (lf 974959) (lf 974959))) (node (node (lf 1564827) (lf 1135014321366990912) (lf 1564827) (lf 1564827)) (node (lf 98531217785703672605851654) (lf 981880382318559272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960491) (lf 129755526299743) (lf 7449960491) (lf 7449960491)) (node (lf 3473689) (lf 1098986073164251186) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 872488965) (lf 3162411) (lf 8117477220718175928376) (lf 872488965)) (node (lf 1581217) (lf 1080980471888609364) (lf 1581217) (lf 1581217)) (node (lf 58829174300683) (lf 1116994970222805032) (lf 58829174300683) (lf 58829174300683)) (node (lf 16980484331) (lf 8117233999950018412552) (lf 16980484331) (lf 16980484331))) (node (node (lf 3154255887) (lf 3244369) (lf 8560280153176907939914) (lf 3154255887)) (node (lf 131403384971407) (lf 7896044212248988041232) (lf 131403384971407) (lf 131403384971407)) (node (lf 63228026200147) (lf 8855401021365870575662) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727597867093) (lf 882786900220477452) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537312403) (lf 3375485) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 8043600154838469885976) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278219) (lf 8855392024062220468288) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 990899680093896724) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569877) (lf 113262784528424) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980123837) (lf 7896026204447548293148) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 111063492976714) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 1098976173398310960) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 7305658333200028598407) (lf 3309875) (lf 1098986073835339836) (lf 7305658333200028598407)) (node (lf 126456052375686) (lf 684626310882066448) (lf 126456052375686) (lf 126456052375686)) (node (lf 6241787917) (lf 138546787188776) (lf 6241787917) (lf 6241787917)) (node (lf 16040943791) (lf 990866690986606600) (lf 16040943791) (lf 16040943791))) (node (node (lf 26939175854089) (lf 3391835) (lf 26939175854089) (lf 26939175854089)) (node (lf 62126769446929) (lf 1134986279256653840) (lf 62126769446929) (lf 62126769446929)) (node (lf 8929206032956583854226) (lf 1116992771199664182) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 1062926485121531916) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 131954482479139) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023593) (lf 927825091357114392) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003407855771) (lf 1135020364117164104) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792886373586534460) (lf 891803990382477350) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506840682645) (lf 1116999921649516590) (lf 121506840682645) (lf 121506840682645)) (node (lf 35737953509409) (lf 954848888547246108) (lf 35737953509409) (lf 35737953509409)) (node (lf 16040911015) (lf 107763280371750) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 1062952873400696880) (lf 3285391) (lf 3285391)))) (node (node (node (lf 83572548509830) (lf 3408193) (lf 945866985576218698) (lf 83572548509830)) (node (lf 10994736881380318601250) (lf 7084252365015470014480) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 114912858300559) (lf 1080983764853276712) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279995991730552880) (lf 882808890184925192) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 114908697043081) (lf 3178857) (lf 114908697043081) (lf 114908697043081)) (node (lf 133603213598867) (lf 702645107438092312) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470319253) (lf 8855301948771138011194) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528440393785) (lf 1044942875085570060) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10268893333) (lf 878287699444989976) (lf 10268893333) (lf 10268893333)) (node (lf 32439015923739) (lf 9298113859841822457880) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718556701) (lf 7896161339924160348238) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131196) (lf 1044942876830400550) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 221207) (lf 963877535123947578) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 8855419025868775440412) (lf 1614019) (lf 1614019)) (node (lf 108807751456828358694338600) (lf 108864805265478) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457297) (lf 1062970465587003440) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13624369291) (lf 3539273) (lf 1098999268511744092) (lf 13624369291)) (node (lf 1548429) (lf 1080943082922639376) (lf 1548429) (lf 1548429)) (node (lf 5436465169) (lf 7822284274044454305838) (lf 5436465169) (lf 5436465169)) (node (lf 7852679251) (lf 7748524298456525225992) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 3539313) (lf 12013707411) (lf 12013707411)) (node (lf 16443187349) (lf 954846689523728408) (lf 16443187349) (lf 16443187349)) (node (lf 103367511432038389123694614) (lf 9298239979323086733370) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303956185273) (lf 909808493555744788) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361555) (lf 878301993364799516) (lf 10537361555) (lf 10537361555)) (node (lf 1423205656265465914) (lf 963856087935942684) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 778319) (lf 9150666041026793046100) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 8117414162626811232298) (lf 2105591) (lf 2105591))) (node (node (lf 855771900466610318) (lf 119859854393416) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 118211393151111) (lf 864791188308672552) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726091) (lf 990906273606893648) (lf 15906726091) (lf 15906726091)) (node (lf 3391773) (lf 8707854092572713254962) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p41749 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4576108915ca21b0edc886520f8c7619e2906c0f50596454c08c520b81da482601a823c8feb244c3fa42a7847208fc2df82a6a40f0a8c05880a900b92076489881c9173234445c484592262112902cfb10e663eca901c63b0ce54806132836aa3ff012c71a51fd842a03b28fdc1830395478e8f18f62a3f3085c1e951f78fda24228fac03523d608f28f9c5c30b761c128f8c18d21ed0a863c882a103fd47be01e85c5081947b638d871505c147ae05880ad003947a62cd8015047947967828fbb03363aea58cd1e516322bec1998c0096330cf458c51e78e3215bc3b051e5966232ac19b8c22897b0f9425e51e39eb6132477951e1877202a487d51df840a0ddc8eec177034d476e2649072a3b3132483a51d7831a02940ff51d582ee15f48e9849d117a22fc49789230ffa22cc0d381d909f5201e4348806a3a705f4389849d0a51474610a8172a39f1c6c1b651cd8b7617a28e5c6370c6a168a8e4c3b702720c92488c91312212c5e58b91c915f20cd457a51c986820cec5ff4b1786860ce419f8b16a38f471c4b083411335471e1a1833f12d1387e04a81d296772cec70f819f0342382270fce1f0336384a70cc5bb0bc92cee70c8e0f033a399225ec69509792c8e59d8b229deb3bd44c851c58302024c0e551c38f4618843af44bd821612f27a9cb4900962af24d4c9a913ea0cf44bb4ef593ea0ddc4f24eab9dea3aac0cd8f52a383166c00a823e86df0ed41b751bf83d607cc0b951bd80620172414c85b10512cee59d833d0666303259dcc2f066e32ca591cb23160e0cc459d51bb820212fa8dcc01500b946de8d691aea36b04ac8d9c01300b946c63c085fb0ec546be018823ea35b170c2df8790a35709941b642cb844a0b2a8d4c20d02e5469e15b8c86a34b0f9408084bca3471c6c1b751a18f4e0f428cfc3e509792c6658c83311661467630f85a2a33716bc01485df00b2466647287cf919e1f3a8cbc99f12da0cf44f5519582d2018a8c9c32b02720504031519187c216e4204518fa0b6419c2269070a31b16ec11d486b8766085c1cd83d0905721ac415518b813e0a6a1b8c3b506e146261da871b06e1461e0c181d0a30b083c04a80ea85530ee41545183876608441e65181844601a412e517f854a45f6321863f0b4545ee111806904c50f563d983d4a2f33b7477084371dad45de21f843520c138367068e3501863ac2706c0c5019238328bac43920f945ce1da86870d160db28b8c22300de098a3f6c8cf0fd91fbe42d87eea2df165c2cc8726a1a31714868516d8b7644f28b5c49322d302ac239516787661ecc10f83d0a2cb1e9c3b151638f66087c1e951618c5a0ec415b809f053123d63cb870d0c2a155439e865d1242248c47a515f815203aa8aec3a122b71e9c1e951598f320f128abc21b07a51d9e04a80930ece00d400e51559d6a09fc7da515381de1f928a8d13d0f421e4289dc21d22751bce37986ff0f2120de037826081df246c41b40e981de07bc074514f85620aec543514d8156039a8a5c5a30d56188a8a4c10b09810c5e1d78316a28f007c76c42dd803a436416e8328a28b01dc2145143830a06042145141925e20aa3ffc9230ffd44fe435888ea27b1c5c38a85a2a27702a4076513980ee10aa89bd06f2256417289ac607084e1c742d1513387660f52898c1e101a144be38c856f0ec544b60bc852aa25710ec76c50e7816a439a894c0770859449e1d48764a24b41bc2218ed8a247086c0765121875e08a4316829b03ca0c6288fc71302fa0d8288ec3b50e4a1e420eac0a9043603920e9c1d303d607523e5c91d0f95446e06f8060a23318ec33b51178e361e4288ac7a30eb9444e458892f0fe1444639884cb0d4d23ae48588eaa21f1ccc35347bf8f7e241c353510d8dae0514194510b8c921262884c6690cc61e42883c4c901ee04623f5c8f10fd5441609886bf22070564880c6eb21ff1fe44688916a1fb18e433b50fb8c760aa287cc3af025e1b0418c86eb108624bc48650f78e32151a87ac6f10dfa1e42878c3e321e143ce18e867b807208fa33ac6750f0219ea878c60b010210aa874d0e91d6943be391836ca1db168c32386870f2143ae07e80fb03fd43a61418fcea1cf191423950e587720a9a85ac64508ed1d9e0d781bb012607fc07d90b48ecb1d943be8766a16b025c00e81af037642d240dc139068e05ca3e3c7c71035206640c8873919e21ca871c77b0cbe24b4435c92f11e51ede3db886a911323ec444481f9236207a870c4371f95437e2f985f11f0522963df88a491c316bc1fb47bb8f76238241ec7bf107921b63dd886c902b205448e88389107247440a42a387720a8a3e1c7c31105437627483e987be0fa2409c91b10250f9e1ef83e6a1b720ec411c90b10451f7e47d87de827f04fc0a1801ca1b3050409e801ca1af04dc09a801c87a70ecc1e950d5830a151a869c09f0566034a868c03d047d433e1c4821107a54336425892f123d0f1e1d583c6a1971954329902aa19307b40f981d0a18f405421c900ea18b06040c2842ca1871e041f083e308ed4306807843b203142fe1f183df206610ec81e50bd83de07d40e850bb8f061df40c1836ea17342e44f9894d056e26c285cd0b9137a0acc4ac504da09a194c3278fbca09b3efc32a904ca1730ad415f8946a16f00d485ac03903fd42ce15a82bf1521) (q (ReplayFast.packedGroup 6 0x4abe0bb92aea5d305fc0c0801ca55f0dec95752e7825e05628adc21b22b54b960c281d0a5c707fc19082aa901b1f7c40652e1917e224296fc8f30cb947562ea804f23a94b760c19188a5b71dfc3c28762a5b31e9438d8762a5af145c03252d58d9e1e42969c41d25a318cc22b468f8d1e1e42967c211259b1ec41e952cb8c660a62964c78105514ad60c192b4a58f3f2c21c8fc4a58b1c8c1b852c38e32159c3b15175813e18b48ba52c184ca49d40fa9188a57f05dc1bb81a8a57b0df43cc83c6a577486406852b990f2105a95bc09f0566034295ac265256749d43c38370a56305dc957c70f06c54ab63d7858ca5571e64954c3c7254f1cf4952c90710bd4a8e08d801ca54322d427e529f809a034a94ec09903c2198294dc3e920dd49ce3cf9272a533078493d5297a2821f6294ac1f902e54a4e389841d0a554a461e2928fa44a0562946d0d906554a2e0518458a5131c942a5528781220072942c13309f94a0e10a80e4a50304e419452338c5648ca93fc0a108b2104c32f527d8566027c93dc3c72472034216fc71f030e0b7c1b952798c5a0ad49395277815249d613290e4a4e748f4938d2290cb949be30a87970ac205e4386841d0e7a4904295526d917a1ff2935c73d24d3201c4955267843a02ac076526582fa14aa931c0a92309498609c832aa4bf00c411e5131a26206a292ec6d70f21496e2dd823ca4b305c403252578262056292ac2130aea1632929c639015619e49008474a4a306142a4524f8c56115a926c04f01a5492e2649068a4931714205524783ea039a922c1790ab2490e386852aa48321f4494523f8222069a330c36304b2439232dc6610eda196a91ec20524771e7c1e352398fc2219291bc0a921c948d60549216a467028422b523191f2197a917c7190a9148b631583ed08b148ae21d81a8a453219c47f52278ffe1fca912c7f910c9488e0af81fea10f10741f69086a4430fb420b521fa336018290ec1790e1a486e24e8528a433223c3ec52178c76439290ac64521c9484e319829aa42316ec8d752018b7217a28eac0d322b2197a8e9c7df1005471e386852887ab0ecc1ea4829905220428d5c2112265466e016802f03fd464e3e0880ea317085c899517f83d223728bac0d10cba45663f188fea29f18e423a405d8022017289ac6390ce1238638688e0a25b0284069512b8c7219e2892c0ad0545448631d82a485430ee415051118aa6475216ec3b705b943e61db9192a1a70ee48bf4b238826466a4d4c2b1224124e62d49110926f0cec87c4935a24a41aa499c3b5240124be2bd91d2924710ec8ba4921a38e26a248ec3b12315246e1dc91aa92272c5c591490b857a453a47dc3ab22b120de2fc883691c315ec89648d187b22382467c433225523161f1913487930eac1e4429987620a6212fc22304bd098e111826284c3088c130442187b61082434c20b21a50fce1ec83f287f30f641fc4319875e0c62117c221045d08b6110822c85370ec414d429587620a5218ac3af06290a5e1d8829684bb088c12e42cd844a0b32164c22505910f161d583c487870eac1e143c187560f02254c3dd09510fd61ec83f487ef0f641fb43fb87b20fea252c3dd094912b61ee84ac894f0f74253452b8af614aa22bc57f08ad149e2bd8526901721a4405486790d2219a428c86910a1212643488488ff721a43fd47e390d21f8a0f4c8d103d12016468880491172344445489791a2225a43ec8d111891f8646887e090b7234443e47f991a21fe2007c85b001d216642d88588fa3216c3e8484190b621023e0c8cf0f81232e46788ca914f233c45348f991f623e244ac8fb112921ee47d887a915b244c45648b5922622d243cc91310f1241e4918920917f248c45f48ab924622aa443c923110d2136491884c91b324bc46c47c5925e1f1245ec92f117922c649788b0911f24bc447484b925e212a421c92f108523c6478890690af23c442b489f9216227a440c90b1101215648588549067242c419489d923a2272418c91d1061234e48d88d28f6b246c3da48a1923622823bdc9350ef524c649c877a925b24c43bd48dd926e1dea46dc9330ef52366496877a8b2b23642ca48d791ae165246ac8d50b29234e4698594902323742ca480f91b616520f4c80f03d1203640681e8901720440f44809901607a23e2c80903d1003e3e2800e8f831f0400747bd8f7a003a3dcc7b9001d1ed63da800e89df13bc1f44361875a0d821b1c3ad06c514b62bd852c8a5315ec29444f78afa13da27dc57d09f513fe2be84fe89f315f427c44fd8afa13f222ac57f08a911662bf845889570f7425551cf876a473a8d0c3b323410f5610f83d4a3631e1c8d851a3876a468a8ddc3e5237521ae1a6886aa2e317e48b8514387c6450a8a2c3e32289452634a9148a2530f8c894511f875a447a89cc3e3227143ee1dc90faa1df0ed487742a587720a92155c3b9055510be1f1842e88530f8c214442787c6109a193c3b7064d0cae1db832a865b0edc19644b987ca12e21b9c3b506e50db61da836c86d70ed41b544c187ca130225dc3e50975102e1f0840a864b0edc1924329876e0ca2867c3b5219d10361f0840c88130f84204440587c21012203c3e1080d10ae1f1842a885b0f8c21644bf87ca12fa1e7c3b3079d0f461d983d0879b0ecc1e650c587c643128f7c3e123dd) (ReplayFast.packedGroup 6 0x1f1c408543f91061ee2a1ec6151a894dd636b9374a87700442155187872a461a135c26b03160daaa1cc22d058620cc40b543786f61a9aa1ac79d28670f14a1386e6a8632364a17c90d0dd550b610292fca85703e434184aaa7bb4f7446e400b80160b32a14c79d0dce0f24a13c8671231509647888eca8470b344208810a84303bc429541f8f3a0f22a0ec59d0d75506e3da87e4a823090ca08540f85ca374c1758daf1bae09d46e08dc9077a177c12183b90766503aa0cc017012d505e1bd8ca8a82b16040755413804e053c029510f899219fc887541185160ef416046a58dc61a92a07c28b17d9503622d8498a7db16bc9f6540980ae46642ee53ed881e19542ee53df8b5e17729ecc03127fd37f6344919e9b7b19dc2f145df9b7a0edc1dc918d0bbd2c8e37c85e2962f19ac2f145df87ce36f49d88da9076a0ee41db823b0b2e08e400882710b5600949ef85df1bde50249ec8ddd1ba6373c6e083d908260bec17e82f5044a36d46fc8dd701ea1a041ac8829059a37849f6883e901f21cc40747bf8f7e21c2414c5f9105245c22efcdef276236a412a93d91bba104c01485af28120ed41db83b9047208ec9ef80110b2e373c13882251b82503458b85df1646237c010801f1b6a36bc18382831bf21a046fe4b17865e07ec0f883b707661b8c58b8df9060e05caa06c32f0f060edc3c683b30292053c4898db5060e1c12a05c3bd14e550266f793b103f60ed40f881f7076e0ee42d285a71bea37e46d4823904760c1c9ef82830022165c17e83031b6a05cc6e78daf039609c46e98dd7029e066c6e0835915c5501e2cb8622916f225445b54058d76500e2ce8622a803037c9ffc16900bd4ff6098937127f743fc0aa482b856e4d54415891ca7f30afc15b8c7e99930cc466453f78bfe44e29fac7550d754fce29784b8a7e30ef41c153ed90e64fb421553df876a0edc1dc82390476004c9ef53ef8052053c02c53ed88960fda9f5c3b507724fa6305808104e14f9e32885dc9bfb16bc1ec87b711a623442fc85f3089610ac6fe53e58be6234a9f1c59708554f861db83b923194f7e2cc82e0a7bb15fc05181e8a7b721b43dc53d9876e0ee49ebc5c5007a09029eac5ff22514f4e0088096a7a3116c87843f38b5e0fca9e7c52f22514f3628093cb8066102a9e4c3d90b5e234a270c4e107d14f1e34486ba89db13b41f453c582161a5417053c38bfe188a9e0c8eb0c31125624a80eca77f1a0407a93bf059620fc07787ed1202045c1a086a4a77f0cd4199811723ee1a926dec3e71b794ef61ac917b8be645ea9ddc4130b5e00a41fc53b98b72102a254c68301f212a29dbc4e707d14ed634086a4a7671a248dd53b1876e0ee49d7c03104714d563169354a29f12548a753ad875a1c3c46c53ab8f3e082c15f927aa13b127420e854f21391a3e349868ea7531c3c39e5329803a47ac99453a78112080c0d453a58f5e087424b858ca7471afc37253a18c5a123415b865ea73f180431152d181464b429cec77f0f1619ca9cdc6bf026213f29ccc21707994e5e0c787250a8d4e5605280a700394e4e0c0817f2723016c00e538fa4720f229c6c17727171c3c1b051898726462299cc21f26714e2636a832ca70f0e741e9536f8d8a04cc18c41d5843602a40ea936f21c94e1609886bf09f54e0e2b0926aa6f3086c9bc5381869e1eb4899526b86f649aa9a8c37b26a14dfe86c801d05a20ca29b7c78126dd075613a81d4a6fb1dcc32b537b867604bc3608318a6f30e5c1e649378bae24da9bbc5d118d14dd60a2850ca6e31afc37341d583aa4dc40548781055200c410d8397079a0d340315373a2f2248c8304105821204140ff52b1983a319c9588b82a6e3086c9b7c39707a54db60088062a2b70e6c8ad536b83060e340e55369876a060c0ff53678ad216329b2c18306e14d8e28b83e8a6c30134973535f8c8a02d423a533f82664cfa97ac363109a217a96ec39525b9461e2ba8213230d4b7e101879701124bd2898c8d925bd203610187e1100a44c2400c1330d8a07a44238316834702c411882a882a3203406840bb82ee0eb41018801034602ec06088090fea0542400c8010ffa1fd43e280bf02a108be013822ea6bb12649a1c64526854d6e90a8498a6b301340ac53578e1a1cf29aac2b70cb94d4e99881a6a6a31854935534f8f0a1b4436b91a50a8d4d361c89186a69705fc09081cca69321244985347a3d60aa29a2c3e507c615129a1c0b505514d060c181cea67f1b1418b52a1a542224a99ec80b11314cee0c481fea6731ecc2c65337a432034a99ac77d0f0215240fa8472a66749a40d45331900a213a935c1770e1e49ac0d4532f8fea2022996c0270b62464a995d2690e754ca613390e4a64f0eb442587c506c204b41638328a64b05e429453238f762352990c265242b02d490a531f8f82209a98ec27d22314c6e3c48762a633084c956531787d611c2947c799251e0f2298ac72304da0dc2989d19b00394c460fa80eca61f1fd443083c8a61b00ec28485c108154c2e3108676a44f0804088815b244e0692984c1850ad20742983c0a501d54c160c7836ea60702643e25301825e1f1297fc11103494bf61e392fb83524be64028864a5ef028406852f58c2a45d292ac7a524a94bce3d1862122314bc63c39274a5df1ec48ab52ed8b021d8a975c10f02a9))) (q (ReplayFast.packedGroup 6 0x4b8697092d2ab33152c0f9850caa3b04cca8e559781464a8609992a0a4d349a40d3559582624a42a8ec47b2541359623d8d64aa0b1b04a8e9504a5430fb436292a0ab27420c207905aa417497c905473f8f2a1a7c39f55918ab61122ac7c7f506ea21841e2558d8222056a991d32327bd15be2b79250ab1701349105589a7f61b9aac3c017002602daac2c2cf14e1560e167910cab03051419652cf87324b3aabfc34d226555f61a6918aaaf704cc27d5493a926015aa7fc5d129fd55e632b94fb0dd94d261d786c526924dbaabbc58d03d6151a950d2a108b155d62a7841d20c155ce24e84faaae31daca885221826255a4889d11302b1216e240879b0ba2195c42d9220aadf0cd4a82556d825e0cecaa69504aad7157476e55698262556aab3c2cf234555960978316aac7015c3e587b8aac30b1c18b555f8a92150c0c4919eaabb1574224555b87da1afc27e54fd8f3653f2aacc55d02223c7aaabc5670a9155560f28458aaa743ac0a3473f8ab61cfaaa8c10703fd552e055954aaa9f1b040979102aa9b43fc0ac554b80e601dca5d952308e143068608ec4a0531cdc3999028aa9316cc1fd5547831e061c25f554582b243fc3735543828a0caa42dc85b11f9550634f86eca8bf16cca2f553f869e5422a9ec20506fa23eaa9dc21d01c954e645f885e83af041425f41ad82f24ccc9ab41ab917a4a4a0adc1ab03ae06b20abc15b03b2055aa9bc1df034d54d6a93803d0c8a531a865cc2d066a302a811c79d2521408686590230ca24082a99c343167154c6a978e59048e388aa97c2531e9309147a4552d960a30b41998c0aa5230824948552b805e1432a94c5d117f5549e01e823ca2031b048809360aa4b0824a89550b8f0e1e04a855523807614242054f33809a39ca797c65120dd3cb679686550ca63cca796cf2f0ca23cb2a90c4992985547e018802f065954769d6890caa3710ec22b5519807a1022a8bc84526dd4ae695c8892aa2b0fb491084fd116221daa89c3c528f751ec430551187da13f2a87c1f901c954362099058a333466402b550b8ae21d72a84c21b2265130608284c0aa0f52ec0548646aa0b1b04375550380664642a80c18306dd3db67b682451d3553fe3cd86c129fb195c37594fb922223daa7cc0a9054553de38185eaa837506c08c54f583d607d407254f3841e072aa78c45d227153be0198408a9db1a0407a82cca9d703d4a50527f891a49faa48c3dd2921441e264910690530f6c41448018afa20028bac2b722e949ee105927a85bb168416e46a58b4e1a92a4bc4c7292d504e1249412a88b16a4a2253e78b4a4f9a415c62d10554d861039360a5bf122c96f52798f3e49e293ec20b24f946de9d891b6a22f0ed488b545980465162969c0a325a54ad61c892b4a52705f494952b784164ada916c481245948762a9921ca7671ec4899538d86f64e329b3c21326cd4af610292bca613084c9844837844620da4d4c3390d8226a226fc4df2765453e055914e90d71e9c4354f919f220a2c7b454e983d607d407554e788fe028410588fb24720332a72c0690be60982a71c52f0859538637c91cca9bf16d42db8790a70f08449c343178d820c5aa6ec39129b70994a3254d98ad24c62a6bc07500e24392a6ac01701c2534e0e18096a9a31e2c3c386972395533e2cd85e2a99b00ec20354cb83e607b40e654c98bf6168aa63c5bd0811531601b81fea987530ca62841329795316a618e6f081e39d2a61ce6b297a105482854c1869208eaa5ed4bd20d952fe2d8822ca97b10542089056a97702ac0ff54b984120552a5bc9710b4552d6102820b041228f2a59d039086e40ca93fc62b0142219443187e1112e23e493f80d2a96318f42d154af8b1a07ac0f785490f0e11caa56c0a1090a18ac22c54ab8d161aeaa54c07f0a6e10b2a53c7810f0e1d7299dc21523ae4cec9c854618f5a5182a52c21d092e03aaa51c21107a119860ba81f50cc14afe10292bea9431a04165549f86ea072aa4ed371293722c4486511b8062446a9f7c02127dd52660b88062a92f067c39a9106a92b204c3e454938fa221d29f2c2230b4a4f92a48c0f90d06508aa1cc28b2871523e07c82cca91b16c4013824d0459522e341830d05954cf63f88158a65f4cf422b4523a65e054a290c5230a4245faa44c03100c5521e372891111b5521601585b307ed441e33f91f7220d520e45287bca90322d4404547f86864412269c4d307d151f6040860b085d51ee48886eaa8eb0afca3a5479822e47de8fb86a6a597028c965547787521d8aa3ac79f0c56082c2429473879248c69188862a8e34a9439d546f851608b2a36c101097545261f29148a8d717fc21352fd8066101a94cc56109160224101879706fa0afc94c92fca8d31afc098879d06820f2443087f5116a24440ac946789fa104c37554658e4a063c1b8546386fa0dec59352a98f321c3495452c7a58e3ad2a30c21706a644ca924c03d2491468e1c791a2a22f1e8c88b5153a2a60b329f3c25327cd491e0f59246a8bf00ac116545d8bce17a431c86f2a8b71c0c2f4517b859a436c8bd48a7914e20faa2cc19b220d515e38c8542a8ab17fc21554538b2e08f2a28c60b0859513e0b7816303fd51360c2854aa8974d2418c54498b961a82a23c5af082600a41fb5445a21e066c48487ed220d510e38d875ea883) (q (ReplayFast.packedGroup 6 0x432c632558f9a162f146a28b471ab2563c65e56cd988e2c1462895f517055b2e502917cad9315c42c656c79cbe40ec20a9034acfb1a54b3e56af88663f12af6cfc72d5e3f32918c7870f021d7c35894b0979f1e7c918923c95db121c23d8bce81cf08540738aed2bd95b160bb942cace70814b3956c3a022103c80656c182220804b5fc33b2bb9509e3ce942707915af63c796bb820a12eab5cc6bf2a255ade2e8865eab1f0444ac741d78f1e075ab5ac209040a2b9a4e9d5f713a55ace3c3878105ea0bf43b055fb8f0e1e2cafd56658f3e0f22afbd665068257dab58c79f0cb95abe2078fc2ad5b03fc09552ff84024bfa32cd4fb0cb15aae3c0878b2d531ad438255cda45248ea576c1ed03f2039a27bc6bf09ed2b86104820515ce2bb4ae68ae0ad4f09940c1839106e15a961d2826505ae473ab30c787030e59841b95269a4d21cf2b51c209040a2bbab50c1010d2d5a7e1d287870f021d7c680c6b122f9274e4e98976975b34041bc837d175934065f383771a0144be1d4912e9d9739740608ecaad3b5a5c558568d83e607e404190d6acff180c22e842680f31e3c30282712c9601e40ff5675ad1a0afcb3a475d8ad61d728bcd67f14d1248e8bc93731246110c83252418f320de494992412751509ea1386e89d8f3b1c0608e54ad371074773554d826255349b856998252074a91fc55f247d5456026848d0ba21afc0989514acff59fc52f569794ba297c1bd8a9aad2b18549d450cda19a4abaafcc79d2bf149462b492509afb15842ab855d1af9573e2b895cf239529761bc837d14b95a4ea139370ad1741c42c0907ea163143428d50a9a152160485853f9a7f25a2c68f56918f0e1e04abcc5712af15a3e104820114bd5a36b3a82b319495a2e1598c98ad132a9c56582b515155a1e2fd8622ad0b0e2c1b8566bacd62ac2b41c7870f020a0c13f875eac7f1e1cb1f91caad03474c066567f856a296ab3ec10b097d59ee2b3875cacf304948d4472b91b21cac37256778f0e1e2c1c59619859e58641b756759a620adc64456738d820cd4a895549805655228b2c39f22c959c62b99318acdf07ac2c6566d87fe00fab35ca93056a2b6a9a8c79726a159a6b359668a34f2a8c55d82b5151142ceb3690b31a5e0acc65150b3a166469ab36cad921662abab35c2bf056e31eab34cc8d0566342aa47c681291d573e3c387812b9d58ee1d1811f039525c64b6963b12d625c48438972ab3b15fcace55998f0e1e2cacc566786fa06b2b32d5f7066a25924e9c9f50666274ab31c38b059e09aab30c78f2cbf040caa854778f0e1e04a3b565d843a02ac24980eaacb71e7c1e2564b80fa592ab2cc79d078959561f09654acaf040409555798d721d82823c5d10f3655e218ac12f06292e961bc8ba4a08b411c3289044acab0f8cae89653815611c2a89c79d2a255946053803eac9f16bc9f355258f3a5492b26cd0b1ab20d045a3564b8c0a09c2b24c20f012a0392b23c5bd0809543e0f6950eac8b029c0a0803e99bf34c45dc837b19bd58b6b168bbaac6b58d45d8564387ca52c2b20c131025e32e2b1fc3a50d62470ab1eca1508f6281ab1dc96b08f625b2b1cc9e908f627aaaecc1ed2bb158de3ce879f1ab158d65e282b5171958ce143836f04e158c634f907eac5f160483d562d972a0ad45f155d18b365742b15c7870f0216043b056298c0610aab13c5d120f558963c7962380e601c40ff5621806e1022aaac6bf07da555427e561f893613eab0ec6890a8557a686b95e90039447e163911ea62307ac988561b859e468cb0cc1f30651585e00b812aac2b344423d8d04ac27138c26894d0ac230cecb00560f870a458ab06c5732749582e2b893a4abaf07b4aeb54678682519ab04c3412bbd433686693a8ac0f0e6c8b1560591722192b01c6bf02624fee9fd86eaab6b11f420e9098a14f56d485356018f2a0804088869f2bb957fe1a283d4abfb23cc32b550185ae5402afdc6b10d2d57e608795dcabef25a419d89c4abeb11ecaea55f3869e0f52af8c89710c957be2da85e6abdb05cc08e9394ab27564c83855eb869a0f52af4c11d02e550be1a3942eabcf08141be88fb284e56eaae3c7950d3e571aaf2c47b20b9578e2cc859d0c8d57861cc9162a8cf04c435f82090f3a0df447d929110c222d44889466ab8715fc94987132b8554de10095370789563e104879d0f0e1e0409795dd29721a64ac755df822208241be855f11f654de43088650fea2014a9b55dd825e1b04ac45421a8420e02982c2d72609576e1948327028208f2aecc1f901d9575e0fc80eaabab0444aac85811e35574e3c787870f021e2c195937f235a57462cf8646a9230894a4855cf8d5e1d72ae6c48729fd572e0c1838d2b930b3c1b7550b8d72542aa9bd53702a9571e9d6870f06f6571648f873aab8722fc49655c185d61d7aadfc55f271a0dec0bb9352ab7b16d42f154b18c8252c2ac5c2072b1556ee3ca869f0dcd56e63c795b7a1d604aaadac581215951de2ba9476a1ff43fca5c558fab1e1d7aad9c5d11e411bb63769568ab630bf43af4815902a0b32ad7c2d3064d56b61f286950b4556ae1698328ab530d1c940542f85a64a02376c6bf116250ba374c6ed0ed61ba2ad3c6bf0dd53e467c88becab4b061425f55a3830a0732ad0c3790e1e567e34f873aab3b1074997559ba526) (ReplayFast.packedGroup 6 0x1e6c2e886c10cae53ec3724b9b83a618945cd8fa31df2405c12390c71d4d3be631291b129fd2e6eb6a95d11f423be4758819b17355d06a8f82150f1e039c88380db02c207fc0b483a501be20743c3878b0c8a1604b1581d30a26145c3588d0115c2006400d81912c360994b8d5107aa3e039c1f3861f0c4220741d2952b2d56016c10a96f50e521e04312878b02d2058413b828301d653a4a83967f015202ac05285990b7a0cac21585130a2e555cb9c84b90eaa441c65f974119263da67b490cb1e925c4c2e883351f21324e23d8487192634541568c46a20f441cb6a9747ad86405a7b4c24304a23da2a09c0212825443e2d4910ea88b008ca2252df856e4b7aba2c1c72dcd5b263d296c8ad1f081cb4755578e32555aae9c6632b79540638f9500ab571b44ad5556586765592982c72526094a2e319928aa85f1b44a17456f8e3215baaa1c6d72a85549e2e29526a9e3180ca78529b89864a6a290c57b0a414cbe2bf932ea8470894a1151d5891a4752971c3b925c5547e1d2951f2a571e1c3c085b52e7e574c3af551f874a1e1c3c0952b0b021d8c40e96ab074a039ca9584930b02037c9b696f50f160f9ca2a962b05e2018ca8f89132e87431c762552b903a5aac07395b1074a1e1c3c0878b2e861d7c3b186b10d72159c28d84bf00c600cca955743843a039c1418063014e03aaba0c78b2bda59fc9308cbeaa0f1e3ca74950701d55c66af68cbfae3232ae65f8339067e32aaa9ac5bf2a6932fe65f83311a19531e23094c6ae7f198caf74b5d867a0cfc5ae57318b7a168a89bd1372e6211042198ed6ae7b406480884411d895cee219900eae7308742c651079f663ebc7d08eb11df23eac2d38023220d5cde06f8674ab63004c031541588623f1240ed4152b61095e12b881d10c15cd65138a2d093a287ab99c603084d5cc6770843520c95cbeb52917cad6700cca6354158506039c0b896b300c6029ca0a56d5adaa5cbc64682ad1a155cbe15882bb18f55cae614959717fd505610e9414ae4f16f423394eeae4700c4b7756f780fe14f40c84aed95da5c9ab66c4c91db55a3663a8c7f06ee2e3ab3fd15f2ddd5896b128efcac6b10fc7e3562d9dfa132c7e855f9855a0aec64c55d19876308c5bc96d32e5954be1568c92a5db1394adc40e7a5da039c24b80e8a993199c07451d18cca03a23eac3a52385075e44e87d481cf4bb410e9725229a578cae8972b074a5a443c3878103ae144c07385812c561d8c570967f060e09dcb4691d0a08f0cd46024f499892303462d959717f52b86aaf9455002e467c8f841d7ae564bb410e9725229a57bcb5595e3074a5a443c5851b15c251dc2ba92552612432485e85fb03ae5c1c2864ae19e925cac976821d2e4a4534af795e32ba2532457096ab22b61e2c1d296910a36550c48996f7208e1604b1583072a5e2cea7a4cae12e564bb410e9725229a57bcb55915b0f16578cae894c9074a5a4428d954312263d24823d72b074a5a441f48fa29e9358d4b1685d71e923962570d72b25da0874b92914d2bde5aac8ad878b2bc65744a6483a52d22146caa1891307d21e1c3c086252e465bdc23c85812c561d8c34c860f15c25cbc8238c2f2e663192823d047185a5b3458295f9181546c61f487870f0218943b191b10ec2163430784270d3211e4b979731208e30bcb99cbfb056a5cb2b98cc51218e55aab97d6d52e5d5c8e5bc8b851706174480b54c98b7e5324b914b9b97362f1c5e286c10ba653f2b97cc2318765cb610296faae575bdc2c096b2ae530b941965727977a11f45e2514d843a124c8a6572581520392b91c7870f020e943af969f2dde5c8401c971eae4316fc11d571f8f160bc4194571d84ca5a12b8dd4f9238245f2b8ccc23187a0cd46005717984630f41a08afaae2b2c1457c82b515e55c4e5ff8be9056a302ab7dd6fb2cc95c4616791ceae1f5b7c616570d9c6a3ebc1268f38ae171744b84c41d20c554de0889536ab831e1c3c082f12b8156c63c3878105ea56c2b83c5bd08c2191ab82d6fb247553fe5b98b8529fe2e0a570cae115f208045bb4ae195c25a8ab81c05102b15c062eb85d51afd5bfe2eb85d516d551a61049468adfb1e6c37656fba4525ac2b7cd1f128a95bde97680e8adeb086c1cd91a0a20f066c88356f3a1ae4742b78cbf3184e0ad462856ef8b7e08f2b76c4d72cad5bae80d84c920255ba670d8e79099239c2b73c4db2cad58967e884c91f91563e33f86a6a5db4bb4ac785b50f0e0e948e195d38d6a17a27e1cfc71c7210447e1558fabde4bb2a85c18f23454bb69768283092e19d2976c28325da576498896e70506456c3c787870f020874a859477227603b4a5d962507d2029c1d294c70ebe530c35a82fd060e4744ae98b192042563ab73c28325da44ec14183e72dd2024404a96e70f0e1e041d2875f0d6a1ae4aec915b043a03b405382fd060e4744ae98fcd16323ec47d4864f2b1d5ba614186452caa48c61d29230adcf0a0c97696e2adcb0f9cb6b52ed8f0e1e041d292ecadc70f9cb6d56e185622c2ab6fcc1d06ee2e0ab6ed6dd2dbe27cc15889b0adbf0aec15689bcadbb269c4ca82b513355b6e7e38fcd082a38e2b6cd5d9262203b4a5d9620adaf38e47e684131f855b565f78c23056a30eab69cc3b08fa30cab68c7870f021d7cb67c6b123955b161bb96c4a197)))) (q (q (ReplayFast.packedGroup 6 0x367489c912908d214dca6981fe881b378c03b889d1bd6183c20691392252119c2b2857d0b0a160c2b48d9f0ce236dc2648d76881b165c3018dd1084610342b493d29ba315ec2be92231b05227628084d10a5e538c2ce84b8891f193c30780b90b9215fc6e888a3113a123c20a8dab00665cdc6e580630afa05c42898dd504a231626e8c67f0af615f4be284a4913f138434ec3e70d3a03c21f9c0f107e60f9c34ec43d1bd90fce1f9840f0d390fce1f9869d89c2377a1f9c0f10c9e10cc6fd85a70afe0f642d783f310e221bc3db886d11e2227c46f848f0bb2110405c869d09c237ac6f18db100ee5ed234ec5a709a20fa46f18db10a5e4f3cb3e97b90bda374434e822511a9238e2bd857d1a95226e2fe85ff0a851a962ff85a281e30f9c07845db8afe15ec03785f90841075e31c916a81e337dc07881d705930a0c6d841d7859236dc011857f04ee0a046e58dc31bb2195406280690336123c0eb808c859337ec2bf83011bb209dc6e58dc30caa0314247889b103e1edc07783f31bbe5f0c34097ad06b20b246df918106160a249eb40f19bf6103c20a83e71bee377c6d588e30066169c23c8dcb0caa52646ea86e304a21a94be085db11be03bc45097c71bd64f3428085990b8a12f48cf8dbf1ba203c4bdb57c78af615f433f97c5899212b46db80f92f870bbc6e857c1806616acbdfc40b0a26018a352c033293237542e497bf1bd619fc25288a112021a92bdfc57d279a14042de976f1aed238e207841507ce377c6d580331bf6169c26197bf1bd613449e68ded0b5617146df94991baa1b8c1258dcb0caa176c47188f10d521cd41408dd8af7f130c019867f094a228448086a529323752bdec03300c55eee009812aaf6b5ed404b52238b0619c26cfc097283201dc03880730256367c91157b98af6350abdbc30d294112962bd857d0cfe1292bdac1c7039236dc8878dd8af6701c403b84729bf70f9c6fd43f38afe15f41f944a78af615f407b84a687eb0d04ac4417b80520fd2036c81f00da098c0bd87b4af631a0c16557af8f4e0f3abd6c35905164602bd5c7330b521862bd4c03100c15e9e9f48472af4b159c99c57a3876e1b343c857a18c3a168aa3fc207009651fabb1c2b90f3e5d8aa28c08128a15e6601e9798af3f17842d1579d8d961c12bcdc7af0c7216340f784749dcb42dc1204e139dde3b94209805f1c255e662e28408af2f2afc0258b4aaf2b165c2f4526da52649b49d3533182ee4abc99893a6af272de40258ae69653304c0258b28a6a705dc9a992aeaf230044056823f21f55e36878978d08551a36348868d0f215e3ea2a90f12f1b02b48725191a32216e4b10803d21f55e2e01a97898b7608fabc1c60f2f055e1e3819200af0b1a1c3428790af07160488c569384161e74b4983c8af0344a4391860b06e1493615c820b09064932090c12123d55d9608f91eaa63b1ea488c4a9f95aa0de454f52138146484a91ad2350f5e125c98e9764aeff5adc3bb86eaaefb1b2436385a2aef70f240f288610fea4d629b0c20b06664c3c9b0577584165dd2bbcc37522c55dde1a885ea86970d2c9305775a71e034abb9c2bf2cc95dc624886392edf1ebc33c576d82621afc3ce83c910c21fd445a891129724e1426486e6aed71eb4a845359840e4d62912d2252cc95da62128476aecf1ddc32f44b7896e152abb2c0a929495d8e316809f23a95d86bad8bf914fe0acc6165689a7f25a22b19d63318695d7e20296472ebb17043c85669a9be178a8d3d669234d5d6ebad82bf056a29b2badcbed056e29cabacd24905521914b235757803a47ac01882a8aeab30bc54082bf18c95d4e01b8406aea3082c1e3574f874604940e956b78f365adaba6d38f01a15d2e09c8172ae931e2c19557418d1212e2b98c5990bc55c7e2e886ea90b718ac42d571b8416033491c83c4ae271664b10562dac5a3f2ab65cd351a8e2ad46a28d05186a174ca3a56b380c200b40198474ad5712149d5569f881600dc239565580660182b19cc530ba23142a3dd47b079158ae1ce9156aba307bc0fa80952c764e52ae0c607084d547e3c3877d0ce553fe8268fb6a9f71ad4965c3a50ec949c63c3877d0ced48c62f0913c905f4b2c9688897105d46de3cf9271078546c63d48678a20f16e42f35021805219442d282530b5e104ca044f6996e22e0c15a8b76964716d45914b7586f22dd277dc19d03423bea7a4c39722c53a9e1f0973099b3304c5bc83771845324e5d98cd906f634625f2cb7718620dec6084b9b86f22f9240ec5d50cb5181612182511ea9039ea8f80e70f021e1c1d28b9b0ec6085414395c10c0a160407594e901520294b1940e79e92039c06f8091074a54ac5cd973701ae1e043c3875f0d720fa4358881d2d56547c02d82152dea1e3c312878b02c207fc7539021236e32fcaf691072caa48c4649801d04ea04242868f68a20f2074a8f8b9b01ce0e940b09021042a1e3c06b81ff012202543c087870ebe1ac43b1969f2e36006c1328567032140863c08787074a5c7c3af4ea7ae8e3a9a7a4cb9b01ce0f8491896b29d4f3e8c81096cb2da92e6e073951f220e037c23c83e70c3e1884307881d074a54acb5582152dea1e1c312878b02d25d04b9192610926144c28b85812bc658ac5708699084e2e6c65f92c71d4e3be612182511ebd3a9e8658f492e26) (q (ReplayFast.packedGroup 6 0x1444289813b1aaa2d145178a31865e32ec1a08d09043e0bb41e84a2fab1204445e192550d750fce32083fd08e904ee288847904b611d41fe813a84b718e423395bd045737c42078dde8277144409d822b0bd237c2115c47908ea141c1db87910c0e0ffc28984151b56096c6e88d60827711e423a83ff0a26144409d84151b5608ac12dc21d00bd08ae23c84750a0e36743c886070b9214242898113098603c42bd858d1ac24fd43a186711bee1c9c327936906ce2d946c68bdf19a2363c5d09600827711e423a85070986044c28880f102761e4430383e30b4504ee0f88da30b1a178c9fa90fc822703c41f986ad0ede079c0ee857b0eea1de4078949f0d121a2c33e857d027628bc518851316ce364cbc283b9076e0ed42ef93eb1b42365c6ca8a671942334c67d822b01f212b4089825b2905364e2bd86391813121c6c6413b8ede079c0ee857b0eea1de4078949f0d121a2c34c813b0a26299cbc2863908ce4dd45d09589090e2d925d0cba106860cec6044a678d121a2c33e857b0afa177c6d08d971b2603e425682ff11523664420948a827703c434484c314ce04ec6cf978507d23672533c76f03ce07742bd87750ef203c4a4f868b0b3a299c894965d2cdd2e86197910d163e0ce45814a67821e130c2bd811114ce0cbc1a0833b221a32bc8d58ba094cf03c434c87790af607740f3876f0dce245c3fc815926b20104be58a6722524532be5c21307d244a48628dd505f2072aa4fc68b0b3a1a642898511168a355465d95890dce043c088890f1786241c35882131aae44a4862855b293e1cea1f9c0f10d121a2c26186990ef21dd42bd876f08f211cc31c8b2307e65f2c6a985130a22193c5a28d5519761b9c48789072bf6355c2ad873899770cbc19d910d19755f2e28884c301e22c8c1f984870af636342eb8c5e8d4b0f8c35257c98c9e37c2be3d7b71bed1b3e38e879108e61b3c21185a2a87b50f46a457c183ea11a42a5510186764402953d2a707895ee697c83c4acdf12245284ad789122b5aadfc39b07a5555e23784710f1607e42865289831a062400e5223822256fa6c5c5b90a1910360c7928881e310342bf857d2cde488c28a955715aa03c46af8d41090e46040eb8d7695ab11e4a57857f0afa35446b784870912362c0eb8ad481e3488c3d584792aae4d9c28c85152cde1034078857f0afa5ee40f581ed03de161410f85490a8a0fcc3c28787097a1c0c2398329169e2f346898cc30666577abdcd2230a3259bc206857f0afa5ee45a18b4f090e12245b181d7149d5ee6206966f24461eac23c955726ce1634be2851507d21534be097b9069e0dd41e857c58afe15f45e08bcd090e12245ed81d714c95f0691185152aae0fa42a6966f081a15fc2be97b906ea0dec1be8cdd1a0e344c4f79305091252c48b58aa8af7304443ba81e303ba1dbc93497b78866378aaabd66f081a5ee2a57c7a52aad488eb37840d0afe15f4a5785832f72159c2b283e92446357c8c097b722d5488ebe08dfb0d3e488abe0c57f0afa35b46a797b7091245ac56952239bf615fc2be8d511ade1224bdb916b24455ee62bd857d1a9615f42bd857f1ad2121c2448d8303ae2b42a57d66f0af615f4a578d4b090e12246c193a515a152be20684792f724cd4a5757b9958659be28783e92f71555e2b3966f2aad5ee62068de3086610d41648df68e3b1c7439085a2af6f03c43c3878f0c7259a46f857b58c7211ca206c40d087a10fcbd683e7050637dabd6c3e71b6110361f3840d1bd95cde1f38df0a7f7130c2bd857d08f24bb428d87ab0b1a5ce410993d71a962adc5e084250112157404b8db2a7af15f42448a650aba37b2976c479043214642c68d4f0f5e121c6c44d6b9aa2121c6c54ac38afe15f469b857d0afe121c2448d6b274a2b0a933c57d0afe11e43d597391a6e12245614ac986822b226dec5eb0bd216e4bcd4ac98ef207740f3876f27f5227e289850f0af6227c6bd8b591a8634741a08dbd008201349338ac8891f01442475103815611d2247c3431b791036206857f0af615f424791031ad2352c24384891b06453c56851038a6e14bc247840d1bf615fc2be85650b0a0fa48818d5f1a6e36746ef8deb082213246d58db723364652881c40d091e14bc2b283e9220637ec29a85830ace15a42c2857d27ae18e423595bd0a324bb4a69cd41090e35da976cdeb09924bb46db53d78afa11e423a81fd01561e443789181244612246a8869f1a9d488e56a869f15a546066a08489158d440e0788df0891f123c29b8535081a03c42b285850b060fa4881846908ce4604a918d9d03fd46062dc85c11b461e42881c4052ebe16e46d1448f881a15fc2bd857d08f235a46a584670b06121c2448d8315a2123c2ff8676891f15f42bd857f1ad211a489494a4881b03c423c840d091e440c213842d00f60f9c6f88d9d230211d42c28d60a3031e043c386390a2259a2881c48f081a374603f842c9b7b1de40ee81e70ede440a6cfc78b08ce14326b0c50908d207fa44fc57f0af6143c6b0469d8b6e1b3c2d1448f8a6a03c428785830a220fa46f88d9d29be17a2206c40d0c0617fc2cb84790b0614446de440d81e2143c1f9c3e91be103c66fd84790b9203c432783f30d3a227c6ce84330882378c6d88077113a37ac247840d0a0e367c30386030b061e426cfc50900ee) (ReplayFast.packedGroup 6 0x299e2bd8ce9165633e4471c5d11592380c2638e0482771dfc3bc857b03ba1dbc2be8d871a4a361447194330afa15ec692832f02760cd49408cca91c715ec2be837506fa0de45ec90bb19e922ae39d92a52cb10b2e08984790efa1e04078868911c60b2c53387af0f4a4f0c4554a678d6603c2532d2a5078d238e23797c108e5227e044942c8597160c089425b8746073a089c0f10596138c12d81130afa534c12d81130afa11e444f8ac7015608748a7912b0b724f2c076489f8afa044c12d80b92301096e12d84890a2203c416584e304b6044c2bd8d430ace0fa42458d450c722d9a12dc2cb01e2138c089857b0a26144412d8b591a8635ec2478c4e8d9f15ec2888d7b1a86144c5ac80f10d321de40ee81e70ede11e468e86cf113d096e28885130596153408980f10d321de43ba81dd03ce1dbc23c93670ace096c5df8ab51682351c6a480ab11c60d0c61a48e38dce55144878041120e1cec1be91231a09123e2eb848e8d9f0d0420a954484b703c41f482cb0ace14440898b67090e0fa431c825b159602ac60442cb822603c434c877903ba079c3b784790b1a5ce499c82190596143c28886cf149a2b3455a8aa706820fa4aa280411b7a3282367c4790b1a07bc16583f30a22143c10c81f103d64ce408980f10d321de42bd81dd03ce1dbc47193450912122c6a286390d9d238e68e8b591a8635ec0268a66859711e42c6821926725ce408980f10d321de42bd81dd03ce1dbc2be82cb15a234945b08d7511c614540268a671b090b2e23c858d043207acb9c811305962992533c3412a89299623c933901e21a643bc81dd03ce1dbc2be8ac71552293c28a84d5156e2b4c87b939706822a7c53342cb88f216340f581132e72084c165857d2302022424480f103ba1dbc2be84e709aa2e8487b93970c1e35449c18ce6859715f45328489178104ee2bd857d1a4a0d045b04113827611e408986db09860b2c56bc58d0432146a165c2cb022603c42bd857d08f2159c3aa90fd05f3360c2438d4a859704ec36d8113098603c42bd857d08f21aec34386850596361c9b38bdd15ae1e4488e83b3076e33dc6958ccf06ee0cd417c4ad78afa0b2c08986391ad50b2e07884c302761b6c35d86850d0e044c2be847915ae4d9c165855b168a18e45ed848717812d169b387790ede15f43c8911d07660edc5d48bb7173e2d0ead083350cfb249448895ba859703c4261813b0db61aec34286890d0e19f4a55857b0afa2d0c3c885df1b42365c07c84ad1152210416582cd061a0dec17ccd9905f2366a5a1c6392d0e157c07884c302761b6c35d81130d321de43ba81e303ba1dbc2be83e90a3650bc5a28b6316860d348b383750e7624a440281a9088237da5b1c3352bcd2d1665c848719992d0e68384871a4d2b5e26183e9022603c4261813b0db61aec342868715ae18e46ce879095af15ec2be80f11b06501430a8df695ab0d148b34a318d761a1c34490d491570fa45d0446d831e1c941b7413b8226130c078857d08f211b49b383e9146204ec455851b25da121c6ce8d890c725e1465d48ab822603c42be84790a321be4243912b16c504ee08980f109860fa423c93670292146c37786f9045632849e58641157222acbe2813b22564f0a455c47901e21be4650804126ce1a640ee81e70222054c3f988ab15aa15342674ad588f25ce49eb4ab98e32159c3c881f10b1928c607884c307d21a643ba81e303ba1dbc2be8d4f1782146437d8b4314622b546a8856727f528c6233837506fa459c683450b86fa119a236c1130af615f46c28d4b0af6044c2be847901e21be489584871b05044e2bd81130156142c236851115ae3552236c4c307d211b408985130a1602cc0558a311572017c6d54ab98822377a518c0f10d321de42bd81dd03ce1dbc5a28ab9146255140258c3888db044c0f784790b1a1b6c0fe84c301e211b428397850f221d0c35d4ca1994237c265dc5670d75142e65d847902263344285846f08460f8c36981fd01e25e142d1450b8f0a142cbe04cd183fa07e423c879119a20f841fe871c99a3143429d846e99771e2c08981f908da143407886892c85328620a8daa97432e846f6413b974236743c885351bd9044e08984c301e214441f4813b18122d9c21284c301e21aec1f180f10d1204fc6cf4c0988f211ccbdb86392d0e37da533d545082a5492233c55f265648fa09dc13b01e2130c08983e90a22144c23c93670d321de40ee81e70ede159cbd294af0b1a5ce40f590f70a0211d4bcd825b08ce122c5e28b4707ea342a233ca6114922a8c1fac11107e904ee261811307d2144423c813b08ce159c2c6973903d643dc28084752f36096c6ac848b1579119e0898479027603c426183e90a22119c2a6858d03e2299c12d8b64974310f46fb4a678ab63572233c11308f24d9c09d80f109860fa4288851314ce119c23a863904b656f4a028bc71ab22d24be481111c0e36ec2c295b888cf141c233911c94cf044c23c9367027603c426183e90a22144c5338b678d763674bc24b65af0a1aea533c4c307d21dd40f181dd0ede096c5e38b491aba33b4088837b0c7256f46ac97c924d104ee07884c307d2144423c8473295e18e4a0297c6822711e41f98113027611cc238863d07c2168a517cc091aa904ee07884c3022611e41f486990ef215ec0ee81e70ede))) (q (ReplayFast.packedGroup 6 0xaf415f8c269b470bd41434261a09a4112003c28b0be652fc00382609b43328c1568d2e9b3b57e463f82b11a3d366e3d481129b33366415782ad154d366663f82b9151535c62ce8d709b2f242c6cb82af055a2ab26cbca8f057232126cac3992305364e05580a50855363e34486a49b1b024cb0b419594e60cd453740f3832a03cc08c4b359e922cd26c4c77f0f1619e2146c28d22fd002e1ac800b04c5361ea9390d1242a44348f74d858eaa188a6c1c13122264e6a6bdc0a9055135d624593549ae71b5cac04d7184d2434a6b7c2fd05e244326b6cd651fd135aea238819291935a62168d6128a519fe00f867e9acf181c29a842c9acb116cbcc4d61a8a248542144d5f80f6117c2144d5787ce11047f684431aab16047f84d4f847e463401a90e486971b341a54d4ba472033a69bc6bf2e3d34d6101808922e934b61bb923c9a570ccc15a96fa9a4b05dc1bd81a8835b15640d64d1d86664b9a68cc21d015645acb2980ed0c8200ccbdf4d139a262a0c15f8c309a270aec15e8ab09a1319ac3114cfb8b3a12fa67cc5990bd133de1cf92cc99eb1a3c17044b3831212cc2a24ce9843a01dc8b5878f0c82552a117c38b29b5035601482450b66015ca4a822e819f033c0ed80d499cf1e6c4308863122223e4bb386ea99a70ebc097880a99a30e94b434ccf83e60dba666c79902f21564a164ccb81425aaa661c20b057e028499b94ac99771b44169832c99730ddc91e817725e932861cb83ce98d71ec41e74c09873e5eba5efc21b27012f763cb969497b71ec4a844bd9ae42463433c4bd1815253e487281ff0c8619ea5e6d13f25a52ea629884b897435bac7864937845224da5cfd67d26e9055e0ab8b9184124c3a5b4c3df15c220825b3c43f087a3b825b0c3a303cd2d6607c97b096a310d47a74b4f8f165c8c1954b4d8bfe10b25a2c2092ed91de61568778966f40ec81a840f20612caeaa981fe963f3b148088435201d2c6e34f8cb495db0cfca994ae996d60cf46974ae18b3e188a569c5970bc52b46203840b22d6165c2164ac987721ebc31d8790958f0edc09e955115871b341944ac185a20c9255cc79d026243fcad34ab7a5d2072a54fd1cb0ce520c62489318904344dc3c4c58112450c36a1f822c85870c34161940f1b9e36bc6e48ab7153e37041da83b904fe375c1ac8bea861b0b0ca078dcf1b5e372455b8a9f1b820c346fa85df0f120ed43c183b90486374c13f8dd705fa0d646fc875f0e6631e2161cab7061a37242ef8085050e0b0c12182f51ba50b0e55b8dc1061a37d46e48a9f29ca20844188883010a177c0fe81f128be37745608de10882379c22d8ab91b520394060910b05852ae655b8dc1061a37d46e48a9f29ca208444185df28be37745608de10882379c22d88310f1e1e0ca818def0ce6194455c82c295830c3421d8df4956f0ee41da93e91bc20c346fa8275087636ba186cab706ea37240f881f707720ecc13b82831b822a7c6d7830d1b9e0bbc6da81cb03362e2c1de82e51ba50c366d783750bbe0ed40f881f7076e0ee41ac8c6b061a374c17d8db50396066c5c445dd8b62177255cc0b9018a50346f34ab78502375a54fc5df05163702533c6f90bd128c61a39260945f18ccacb4779866208a479c47759df63a740cf8eb28cff030481040f781ee1324255c67f09551dbea9380b52f311dae0c282130ad2073a294c551125d142e2a99324891f1dac3b4849d09f614a41fac8bf116508ae1dc86430f21079e107809503a1044e8e5867881e315fc07881130af615f46b48d390a2235c42898b51091e31120f1d5d1230907762dc840481e30774078850f03cd03c60ee81e301e211e41159255146108ae0ee8479022603c411587a50e3252bc2c6973907c607ac10c85470d120fd41f48ba10eae2b84a2a85ff0a0601dc2d18a671572376431b8aed0aba36e40cd8db287eb585c18294550ec508ae0ee81e308f203c41f48ba1280a1aec3d786870d1255da0f3c1131585078e089851124cd077608980f10afe15f42b283e903ba144437c8d3704564bf465041dd8aca15fc08985690ace28bc28981dd177a2ba45e8848f16f507762b285690ace28bc28980f10afe1de40898f49295607745a68b5716aa2cccaf38b63065e443458d41dd81e2159c2b2876f03ce07740f1857f0eea1de434c81130ad23d2435d854d07ea142c69a96151aca0df41a088aa8a17142c2338375260a324a1facd671ae60fd468c4a67822615fc69a8489158128be078857d0ede07740f1857f0eea044c2c28583179a146c35d8a2f2afe344a517cd6f1abe1a642af850b06fa2d3c28c8d6d285e22ac19a8cc291c71be490046cf85e20dba165c71d0d4a152209dd3330e75044e165813b022603c423c87ab0f5e1e942c193350846188c5d084e70d750be610d83cc8597044c2bd857d0f5e0be408987a505961b6c09d80f10a1e1aea165c1130f5615ec3d78a2e8277044c2bd82cb0f561ebc51780f10d32044c34582cb0f561e943d9813b0a2615ec367832f221a238c1a08335163d238e59b833b195d1b3e08987a50f5603c434c868b05961ecc09d850f0d9e1ebc2cc85e30a26160c2bd88e31a5a121c68448e38d1215ec5338d571b1e238c5b44a678ef21dbc34c86e71232219c0ee965906ea0f24344857b2bce0de4533950122e62f7c13282b51721) (q (ReplayFast.packedGroup 6 0xf8ca4689f1083a1554830499b929a522c4f5847f292a0f7c1f194d313ee266c1018983291a27c420e95018b024172a69c94d00320f7c1f185750ace260c04b89f10112107476b499b8a9a522c4f5847f0142534c4c180891a4a200c3ef80cd1336013c4f454d38a9a1ebca4589eb08fe52344f8841d2526230c4449783088934960448d24a97f27bc1f689e8a95b0f841f286c10d7e27149ba89eea9570f7c83e549f825213c2a4dc3df20755256a45894d13d627cc24283df093252544fb8ae10c2a41baa4ac94d00320f8c92a94af1306025c4f880892d3552362b4909ea7530dec9d44e938a3e3a4aa45c64507c20f8c05a8476a90707cc0f681ce932b265415c82ad128d26564a282b31329514e1ef83e520e6132478f543f87c20f8c31c8476a8670054031540d8c7211ba9fec95f002a0f7c4a1805f27f9500627a801b002a0f7c9d2924f12862614a00898b0a26017c4af812b27fb01349fe8e73098e386aa00c985274a1ebc00c83df07c20f8ca0082190b1a124404b898707da3b5482a8439209d50064c293a51286168400d801507be0f8c1f2805f12be04ac02696e927fa12744c685430e32264c35d86f90ab6272a9fec3df07ca39c2927d3a5002a20c484f924f00be4ffc28990a127f70f7c1f292f526662844507854f266f1274839533387be0f8c1f6957514494bd61ef83e107ca415482984c71e2d493e84f8213274a4b3441883df07c20f8c850924f12ae284497a8a190c421d9496d8699266628941f6904f086e4162999c9f104160f841f285130a224dd428689731466273c4e9812d009a1e743609544a5eb0f7c1f08e7320aa01341f689730a262892927c3df07c60f942a790731ce6418424e841d141e2544289804d12d942861ef83e313f255d44ff509f830a4d1250cc55b0a9e28d24e5c3df07c2202683d8e730ef7104c82a452d87be0f8c310892289eb262484f81eb030606144ee8a1b13964c3c27a92cd13da18849fd44f593964c3c84f8185143615ec0c189dd0e260eb40fa8a1f266613d4296896f0ef62b8423c92548ef7287c30785130a322864510879b0d7e27ec46c85d12bf914b6103820912a627b43d9962a89eb427c0fa8a1f2666272c0e981851436060c4ee8713075a07ac0ba8015266e495423c880912a6124c506915b083a27b43cf84f5014626dc8ca972489eb15ec927932f112222549eb88bf0ef625bc296851309ea2862404d09f02ea060c4ee83ad030a286c2bd89cb03a607d450f9333266e495423c930f0c1e428497a810f03d2202447e87f527fa27b48b3832f02d605544b753fd857e5ac299bcae1261d4cce1f083e30c4a18ac23b8a0ca61f0f7c1f18922a5eb4f5c092896ea15702544a949cb812a427c0d78085030627740fa81eb002a254c8b189ed25ea11e485593d712de144c50c81331396018440d52f5a1420f841f19255263211c45118a1f141a0de4b5550ab82ea082c0c189dd075a07d48508185143615ec042815105722682850c3e107c6027c05092f4a13f427c8b189eca13f4d1450d932b0426073c987909f14461e64999896f04120eac9eb80850af60f8c1f2855503ce254c9fe8a1f0c2a122c15f9175215642844db8525083a05445068645266d4ff600a83e310624c645069401083a27ec0268e82a13f288c00a83e107c62b842aa8831263219ac506841d13f6427c845841328023a0a9fdc60f14462b842aa924110622832987d33312de082410981cf021e4f5c9959345143615ec3d293eb13ba05f49fd930f0eca1d843c393fca61f08241f083e5261d4ff692a847907560214307827d0c42287c04a8953057e45d40a889b7013243929fdc79f0f3a287c51086b50c421d929f5d1a30e360bcc3b053d787c20f94097813126094cde1f083e3013211dc99ac41d141942d605a90b4a667083409281cea657084c0e85325859e2b0a987c6990d6a28841a095dd27fa4c164e5937514314bd650690b5136d4bb62cc85e1153d47ce366832723e6576a90ec70d243a1e5434f88bd2b894ae60bf811f039d4a1634884b8a4d31afc1a0938529361b9a933c2110732073a27cc1310fea22d4a5c84c709f148e68689342a3df0de43878660a30b08349b451818ede43928b9c20d2b4544fe1a1833f167944ae3c8853b2215448e3a887470f2144761bd90cc95a300cc5688060a227116ca2a510b8d1a12fa87fcc2305662fba85dd2010cf1411661d82b717dd2b460198ad100c54086167832c9e73170436b93ca9a334ae49454ce9892e5dba568c21500660f8479c80ab092659746748085250e435c8ca8d190a26145c1f4972715a24cec9448783281e163444e810c9e9f597424987a50b1a34642b393d49e73144c97e4f2f8a7613c277dcbed25163092703c5fb0bfa1e426e0cdc1057a0aec5234e05985e307c1bc8c689c071ac4a024df995b60ae46984df585762a9a6f7d17d0b4618048724de78746074a6e7cdcf1609337e3be8696975717ec30092369737337c5cd8bab06fa33fa5cdc3771735375e9a196291bad3786362813122264a126eec1ef0f0243926ebd0f10549373e52982b91671370651f8af9057e2c126dec689097d36ee6dd86551e5d36ee8368653210136e610e80ea9b6b5d546da82bd05762aba6dacad9057234ba6d7cacb1b5e31426d9d34321e136be15c8d1e9b53) (ReplayFast.packedGroup 6 0x56661f083e513464dd44cb549587c20f9435f86c129294f7631993dca4cf060c9335589944a4dd44e7558182f25672a81c2050f3e599a4f7c68313dd54060558476a9a71e64bba54bf8e1e1c344f054ad87da4a2aa55c79f056a197a987ca0d0ae6261a8e0ca210ae626428c9c9fb0ae626128b8c34d22cd436e044895ca19b122c69a50a591c225b282fd163010d238620e88e09d730fc44d64eb793ca10345194ccf840a05e40d349f78e1a1e6439d49f587aa021a4f9c32f239224844f8c6cd064d27be07c82cd86b20b3486d917093db060c1b549eb872e31aa256c57d0af612b24f4c7ad22ad275e0739236938b0ae415789b187e226ca4c1c375077a021c4b4c7ad079d25364d183ed133d22561678327064a1e14667452da91626fa290c79f12a22504315820928e5127e3c2875e87df27549ba8a2a82a30ebc1d889ac810f27a424f89f7011627c40a887a507c20f8c1f78521093e27dc04589f102a20fc44d88479092e124c4f989eb083a4b4c44888870a5a260c2ab80870c1e1112296c521093e27dc04589f107e226c42ba918713ae566c1d489c48a4305440428095093e27dc04589f11306155c24f89f7011627c40a887a507c20f8c29083efae72594c1f74521893e27dc04589f102a20fc44d88479092627ac969841d1122221c22341518a4205441f8852d2172184e1ef8fca8a43127c4fb81511dce27c41f889b10a5a27cc316894d013e0ec400a83e30a9e27b428a85170a1e27d4a6789e912d2017c4f794ad0f36174402682070262148474241518c2602140a84613929a127c4fb86131d6e15d444a4eb787e214b485c83df07c64b1a4e2c54f2d3227b2309c49f13ee022c4f883f10a5a42e41f183e50c263adc28f8eb88c2705441f8852d21723aea0a8c49f13ee022c4f8857b07e214b485c89f31362253404f83b10a9a15d42b8898313da122c101817901a205443ec87db0c26450445e87ff13de45840d4892f026609641ba89d72e22271244ac089130514b6296849f13ee1844a6989ea8a5b225424f852d13ed225624f89f70032025c1d48621112a27b42bb893b8d721d9244ac49f13ee0ea40c988950986500244ac49f0aea27da330c3e107c6503224fc49f130652344f88661112a18441f7c3ef13d5225624f89830cc215cc4f6948d13e21ca41f083e307ca27cc57086150b0256d44f595572ca627bc4a6849d09164292330c49f13061ca444a89f315c218543304895aa0618444f54661893e260ca4689f10aaa52aa309c3e107ca4dd428989c5025e25a224fc729093e2b8430889eb0c2619844a693a50aca24ec4fa9639112924ee394849f15c218444f586130cc225349d2856513da0f941f1840d13ae0fc44d886330afe1584a5695c6912b27b40c9801b07be14644b4812b2ba919861f283e30e52127c570861113d6184c20689d70c1e1584101808908fe349440188890891127e1f889b107c20f8c1f2849f06f6275c206861313d618444f992df09422532309c9f10ac20fc44d8844b083a238446188952c724b4a24fc1930e5200641ef83e3093e27cc3d7861113d6184c89b8097274a19d433b96390b3624ec33085790a2a17a249dc3df07c24142330c3e107c60f94acc94be8c27064c00c83df07c6125c04b88208c230f841f18639092211ba24fc3f113620f841f192df129a127c4f584a18926594a24fc3f1136218b43cb856107c60f942bf80a324de27c420689d717ba24a448f8897275a52b44fa89e9245a14444f743f187be0f841f183e529161984ac483f103aa27ac4c189f72b0227cc3cb849f0942275c57085610c2a49bc86689f104b248dc4f4959913de0fb482c44a1893e0fc4330958903aa27dcac089f3291627ac4c183e307ca103493789f0893f1984ac483f103aa27dc4c180a906ea0dec4eb927704ca0a8c3c3836d059e47021f8c66103aa56244c1948b13d60f7c1f1808b13e210742ab9061291627ac04589f107df10741ef83e32c725402045c5671dcd021e49d83d707be0f841f183e5261e15c42b389ed13e21074827906520be3b5c1f883ef0c22184c24f84a10116021c8c9559781ce49daac4c6612b120ea410780952e4a00542ba91951c3d5626ac08ae10cc20754a4689f113ee56044f9948b13d60f7c1f18615083a4192ac0d2350cc155fe04b8b68aaef0e641a69182aaa70c7c11f555192e610344b3554b87c60f944ec840d13fd54ce0f583d08cc33d243305525a8c2250282bc3df07c2415a1d0c21107424682a4ac97f26ea262a9fec3e307ca4d142a181f50f0e43929a6c77d07a53b9e1f183e528ad266e9fe89848cc3198431d94948cc3522c4f5894d07c60f94a4a847f0cc2275c20689f1083a266c9a68ee70112260c1098391030609949b582ef06d54d36a4589eb292a19844eb899b07ca0f8c20689f1083a00641ef83e1012e49d42b996a703f227b43c2850d13de127482f4ee787c61604773499b87ca0f8c20689f1083a25344cd95330032025ca92950313ed266e04280891306084c9a64661a92a266c33089f72a4b54944c1862107521d9435c9400aa670f7c1f18ed6aa4b27a44a6801500320f7c0c98089012e55ac4f6851712d2017c0268e108cc3266c4a6948b13d600641f1870f2a06260c04b8203011215841bd8d251dd21ff420e884b0cc24d144f8550387be))))) (q (q (q (ReplayFast.packedGroup 6 0x130c1eb83ab0f3a08240ac95451b0644143f887f50ff2169c2d788b110c24e141e484a32b1e23c43d387110b2a582c49f4711802a0f7c1f1871111b617d40318e6c8f4f1e741d586bf0afa0f5c2e8864b11ba1c4449e8594800b430c35f857d0a3e1ca426183d723561fc43fa87f91162218448b93852736128c01487a7017244048c983ab0f3a08241e486e70dd6094c2d385af08261efc35389011212240c3e787bb00ae4f7c002862b11a61c4446e47a791624e14251939b0d7e1ca42618eb702a21e741a083c90dce1bac12985a708261a9c48187bb27be0afc4a741519d6e210c35c81310afa13cc2b5801b002a00641ef83e507e2021c1d987a7073615c410f916709e21d841a2871b02a206444e18b2b02fa4c0a8d5c51f0d7204c486183df07ca470475b91ab010e0e6c2b8916709e20cbc97551ab8d720f7c1f283412355470628f86b902620f7c1f29101232646aea5c810f0ae213c28c9c51f22b6021a880c32f06825bd4043498182ea05f44c091a32ace0b1cab2897e8f7f169c3df88d08ad715ac77350c38a3e15de2bb83df07ca1ae4a4f508f841e0254b9250878c5a18ac4b1948b12d93cae02f94c29d6f0804103894296d30f841f286bf2b39277e03194c28a3f145c28f49b1857a4752490c32f0682021c296c7b12355147e49089df16d2147ca67852d132226144c785d1131e0f7c5708615210114b604a89708a3f24844ef8b69002a0f7ca67805f1362147c4af89851286263c2e8804d1ce9147e4d8850f1242277c5b494cf0a5a0f7c1f2948d025215cc278851f1e56081c4ac894f1d6e255a795c3df12d625d44b98eb78aaa589a4d8c50f13be24845b4852d09860f7c1f291c112ee26444ad8129040e147c278452d8f2e1e5451b451fa91a147c1f083e3211e07d4296862508ee284c4b68951141e27e450a862d0ba201344da910506820fc2296d48d1e56421c80f851f0d3226c42968eb7290e430c4ac85d1129d430e04f90c329160fc4509896d141e27e415f9468a18726f42e889b28a5b256c50a809f0a5926c6a468f2b211e05d4843901f13620e8c0e980851d6e25dc5038a2912b628dc098804d091a1f14852c7d901993ade00a805f299e16842cf859b07c61afca5b8955144e27f47498eb6a11f084c12d508b871a4d02843c3ab075a0ec41f8808724ce26ba80fc57d0af62892795c7070e1e1c34a5f95cb2aa227fc4ab8a2d1466273c4f2c5d1220126c6a46851f04260f841f188d910ba23cc12d817503ea060c8bf8525291611c486184791362021c17e91aa93630eec85c83c706f227644f296b713c514964b68131141d147e00a805f299e15fc28f896b140e28144fe894f13fe04c43ca86bf0c56121405082070e1a26c446e917f1172225c9c2852508ad26c61d583b11361147e1ef83e107ca3cac74983ed203e39fc843804d12b2147c4ad508787be0f841f2897712ea147e2e896270a3e423a73fc3e107ca3a0428f8e7ea03f255c51689732a2a28ca749c5a10b3e0f7c2cd83e5296e28a44aa8a27144a01342e88e932c4d3cae2d0859f0b360f8c74183ed296e28a44aa8a271d6f01342e88e849d070f7c1f083e3209d2da61f083e30c222da475b8943129e2544a4685730a1e255c74189549d6f18441f083e32c1a4e9424b8987130a1594287847b131a421c4c54b698c2216842cf859b07c20f8c5b4895f12d625b4287948d0ae652dc4b98e8387da10742aa908a96d302e430884c3002a0f7c02f8b69261e261c4fc948d009a28442aa8e7296d3130c1ef83e307ca2da44c29193291a04a44ff84f1083a15547958e83029e0bf480f4b6987be0f840268b691cd70fb47354b698a1e0f8c4c5948d0ae6289420e85551d05277e490801507be0f841f183e512f228ec4c9948d025215cc51a84f10d32143c5058a2b13be28e4308960d142e257402f83ed009a107473d49df8d7e0f841f1879b0ba21b9448b8915117223e4ab48a17291627049d084a112b924861ef83e1032624844bc8a3b0402568cabf808707560d043ce89df12ba2da451c850f1416533c51585d1220a1bb4a5e8493142d2da630893a5246a285c2b289c11416028c51a863308f656024efc0190172025c4b88611142e25e4505958b0a1e28aa4b8c3e316d124ae1a0953c92435714043837d040a15841ef83e30a1e24844b8892b0c1e208404281a902ea05e4aa88eb70aca4d12495c37d0f3208142b0892b2aa205e49ab81ad274e24a4042894110fa5974852492b87c60f94495954b1d6e10344f2946713bd24ae1be8799040a15841f19357035a24a4495808510fa219c5b488e12a7a18441a08a149d6f552c5129467146525c6043837d0f3215840c983e307ca1ffc402885f125254f44e9897126ae55441a08eb6aaa30f8c1f2955092e30cbc00c83df07c20f8c1f2860f0c2a208404b95dd068225d44b38611092e10344b855dd93ca28dcb3b95c78f5e125c33b4921ab8a021cae387ff10be2482ae3d5c5010e1e642b083df07c64afc04288210c1e4ea4495886712432484a9e55c5832655fe3d9821f00320f8c1cb92cd22ae55fa4e1c3bb07e226bc1a289c3133208a49bd55b9868626928eec37b23b956d645484a893930f841f289c926ea283aad1c3e107ca04c409783eeab3b1b041f749d193a217444e349ad87c20f944d693751371) (q (ReplayFast.packedGroup 6 0x259c3088a0d252621f497989b70c66566c46e847f0f3a254c043895f25de1d6c89b450b8a9a49541cf8453000a0f841f1879b0a16259c46786250c5611bc506496788a600141f083e512cd233e389857b075a00641ef83e107c6237446c95c310fa23cc50692652916594c4db8953012e233c6ba450b88a61e6c2a69255073e1c4c2bd83ad07c20f8c1f2850b292a26fc46e95c310fa261c4979557131526fe1f083e30c4a18ac23789868a1749541ef83e30a1626b6043899192be44dc3ad916292bf00648ad80968a17153492a839f000a168400c83df07c608141bb895f012e44dc3ad93f50a16219491d8981857e0aec4a2450b86ee1c4c1ef850a92bf0f841f1965306ee08142a6839f08a6257c04292bf0ffa1ffc45e885f252624bcb2c83351391257e10e837708a61e6c2a6839f0e2600142d083df07c644dc3ad93f512be48f4432850b900a21f48ef850b099240fa4afc3e307be44dc1f096530c9215341d6859f0b360ad4aeb80eb2a0e07f40549123136a1af446dc62b2b850e7e229800507be0f8c50d839f145a264492a898d0aba257c4c0913722b6021c042837702ee1e6c46d942c93030e7c516899107c20f8c92a87a508a61e6c4c68005143615744d6895f2ca6284423e821d07be1d6c4c083772069257e4c6801907be257c4ab49ad82ee4ce4b9c808712ae0afc1bb889e93230e7c4c88581135a28b422983df07c6533c4ff85d120c610dc83d49ad945a114c1ef94cf13fe17448404991873e28b40028a1b08a60f7c1f28581299e27fc4d685d1132241d483d827d050a13142638f8b2936420cad9835905e63fca4d6ca2d08a60f7c1f194cf13fe1744831843920f52646516845307be533c4ff85d11dbd2606adf8086873f00144c09255131a05dc97989bb00320d5c2cf82710c42286c22983df07c60e7c89b855d010e02143ce8377285a0ab44d249818c42286c00c83df07c6125c2c08923012e0ea4927439f8032456c3108cf7073e08444bbc097050d25ce24e957a92cf1afc360930492b718ac31689c9291626b246dc2bb134915de1f083e50d7e1b04ac4445388a615dc24b8611142a001451085a100360f7c1f083e307ca236c519808b291a1aec8c78a072c7a41a482884c907da3c6c51485130255236e2298577092e184450a83df07c61074b1e905c8aef114c3088a15000a288446d895b291a15dc519495b800a288446d895b00320f7c4c88097011224f62c0956a91b7114c3088a1512b611fc00c83df07c6417420e8a33291a264404b893e88a700641ef8a3708a6236c51d9255132224f44ad895f812e122c49fc0891db124f646d8a3b011628cc2298a3707be0f841f19653142a11f420e905c91b7114c51b83df07c20f8c394861515c2236cb298a1508fa41ba46dc0050e5228845708a370c2a114c4ad848b253515ae1f183e52139114e0028a210b42281ca67856b0d7628ec2298a33291a26442af85810f4f006c1ef907f28a604ac0b489ca88a700145108453142a15de2c0851e8ad7022c5198453142a16040458a33000a288428fc3df07c655d2229d4cf140e0014510801507be0f94249854f0742017c2898581266e28a21d0c5811395001628f856b000a28cc2bd851712ee114c4ad82070aee0fc404389bf0762027c2b887a70a1e4ce450a8a07145211e4308804d026228dc15b80d30fba1f643fa87c502b205e419783a1132115de28f88db0aee1c6c1ba89038f4a55e246dc0050a2e25dc229895b040e1e9c50a948b137e0acc3088a37140e48ec246804d10ca1f8443447a7800a114c4ad851712ee147c2b58a33002a0f841f185710a1e28a4503805f009a0fb473f8e7a8aef0eec002851f0aee3bd2388c0e71af5114e002851f0ad628cc1ef83e107c61e942b897390926143c5038a15145210741f6904e800b001428f856b0b4200542cf83df0b360f8c28b850f144a27f4a5b84532c1618444aa805f141e013420e8e6c88a7167c2cd80050a3e145c2d0850f296e27f42b58a25144e533c2e884532d921c4400a83df07c61e9c02f47118a3e145c2b8850f13fa533c22996c90ad628941ef83e30e221e9e2499709141d1c461f189551d2601347424453802a0f7c1f0821d0b163caa002c51700090c5e31c867282a30f841f19500800b0014861895f02a222c4447851f0ad625cc00a801907be166c1f083e30ae225ac2ab83171282025c24480891042384c58b8eea862f15c44b587a507c6039cb05973922d625d423c896d0c5655520a8c51f0ad625cc0bc86b907be0f943fe857109e2043c2ab8151040a080c043915b128105463d281a706ea1d84b03871b010e477c4b34005a186147c2b583df07ca04c435c8005131a08040a887f10ae213c408795b902a9054628f856b218600144c68201026215f442188b102a2114c508948b13760ec43e2817502ee2784ab391a3139e0b1c19d831688a704c42b5955b13fd0f5e480958e82a3147c00280990d7215ac1f083e30ae227fcab48a110c2211dca538cd12d21001628f86b90262430c35f857d07c20f8c00283d71d6e05441d5879d0682408c0ac8d8306ea1fc43fa88430f4a15c4b4887610e0e1c6c46d87110f8a0264229847713b60ddc4c3471182f226020a8ceb70262021c1cd81510fe2056419797ae87af001428f9101232604c435f857d0e52) (ReplayFast.packedGroup 6 0x25cc1fa85288357069c1f083e503564dd4515857d02a2264c389845316d2001451183ad07c621244be8a35125e1274460887d116a4e144bc83d3125a28e43cd885111ba285c312858108dd25f60d38151291a264a424c54d213e28620d5c151034e264c0028a23291a28640d381511326523451a8453075a0014511871313aa212450b841d03560dd45b483df07c6214451c94011416236e2c095e490a30eb43cd88da909315ec5b483e107c60f94a458611138228e4424879b126223743fd88b912e628ac289955712f2124cad1833b14164d644ae41ab834e05444c9948d034e27540a88993000a288c2298a350a9e28d40d5879d06c7578404341ab835627041b188498c6618b450b861114710d8e0be857b0e262da41d683df12622374424885111720d8c4b98a2b0a260e8c4bc937b05163ed20d5cb69075a522c1f88a17066a06ac42e83c50416257491a88db14711c4e1f183e50e0e1c4ca268a348f4f15fc9ee41518f4e0dec0d38193000a05442bc88c70b421aec229801912fa286c4d689bd012e26d49d28805143e24a45ee49bd87c625c47748611266926b6042808912e24e944a9497d87be58c23d3c1a7032600140a88579118e0014511819300360f7c1e9812b2ab225e21e9c005144628d428988cf141505460a8870f0326069c4cd87a707c60f940a887070a9607ac1e985430ed200140d38a23118e114c1ef850b12f224b4570897114720214b628581299e36ea496c51314560f7c1f08611142e282c23d83ed0b024142463c5610aba288a0a8c1a708a600141f083e307ca1e9c0a887850f16152c2a181eb03ea153446383d308ee160449694e88f4f0f8c1f2877d0b06150a0a8c3e307ca1e9c9a2854b0f0e231c2a68581043a0f4c0a881a708a600144be892d810a26b44968795136a2014494873b17ba1a7c50f49b58326069c4da492d8326069c1d6845316d2285c51c857f0f3618ac49687ff136b4afc4cd49ad810a05441d692350cee183c1429163010e1e7410292bf24d620145b48a17138215fc31988dc92fb166c4b885e90cf1231e0c985a1000a069c35d845300320f7c1f083e3012e25c430888c712a625744a8869f0b02463a463c1a712e218442c080890a9a05dc00281a708a60f7c1f191370c1e16141e993a7100a24a44638a230f2a4ea2463c3e307be44dc307873f142e11fc76c47a7834e07ac1e988c712fa163423c80190326025c2d080050d76114c2cf83df07c6248c68495c5010e1e743d38089135a4ff413d8ecc8f4f064c4a9894f0aba1e9a4d6c08707be022493e956b136d25f600c8193118e025c0f583d302ee069c1ef83e30a9a14e42c0913712e2183c564897d133755fc043497d88a61e741028995285a4aac86d48c783ea069c2cf88c70c460a0ca5248c783e607ac1e9817708a6231c2a6897d22c642fc043879d040a4afc3fe87ff1096217c1b083c5058e0cbc19f83350652265a4bec1a70b3625f424b85e90ce9231e0f583d3118e4e940d3897d84fe25c24afd6d71339231e1ef83e30ad752cc81e43d386ea0ddc1e98086889f188433941a78116069a1cfc79b13c9069e227839f118e155c0d3856b12861264a4594cf0032064c04b855708f2114c00283df07c61604410860f12fa266c4a989b712be287a4cdc0150742233c289805e92fb28144d9894f12bf1e6c69a494388a60f7c24994cf13f2284c2e8962e8ad70e7c46385570ad6113a10fc58120c1069e463839f089e069c10f8cf6834f00640c98497012e18442ab800507be0f9404383771286069c4af8951141e022424e8eda92bf155c2b5c41d0b0215aa4a1c55702fa28349368952918f0e7c00288c70a9a153c27a83a91311231e2278479073e1c4c2bd83ad08a6257c46383f1010e4574a4a897d2b36261c24986111286263c4c2879b056e174431690e292bf00144c48575074e13d2463c39f118e15d44af83bb08a60f841f280050a364dd4afb83df06aa40524c8c34104125dca4afc3df07ca144c467933713f9233e229800507be0f9428f9073093a283c3089735299e589a463c44f073e00141ef83e5118e144c4c5849d0b0241ca463c01b025616042b5841d130e124c4cd456b87be0f8c830444f873e1e94002801907c20f8c92a844f0b1a5ce40f78219012e11c42b58989130e250c2a7841d08fe425a2b5d339000a155c2b58953141a022423f8eea8ad7021c1bb855708a616842cf859b034e142ca5b856b12d9142e3ce83412a6d113e467850b0a9a49541cf87130af60eb4229800507c20f8c1f288c729160fc41dd879d12be263c50981a7083a4a4c513973510fa1afc8449095089e23724afd2f3118f142c2a69255073e0f7c1f18991137a25f430889b52526231c403895f010e4afc0428621226d2646285854d24aa0e7c1d6845307be0f8c4c8898f292a18444c386332b861e744d64991919e142c2a6839f08a6257c043820506ee264430881a7137e283cacd847b13f926fe3ce817d0e2615ec1d686bf125e231c43e886710a223741e3828f06c5069e0438377040a114c3ce817d07c20f949ba851313a60f14432880510fa069c949811112d9264604383770f3a05f41f083e31322594c509959b08f628124c8c08712b242e444f495fa4aa0f7c1f18990919f142c2a69255073e1c4c2bd83ad08a600141ef83e3143e))) (q (ReplayFast.packedGroup 6 0x54422980050b421aec570838913cd19f61f78363034e0f7c1f289212c4a15d40a8800500360f7c1f0812b0b0205a47e189d887df0d8c1f7867d105e24b4490c755124124b6417867d06160f941da81a707be58944968453000a006c1ef83e3072615d48b1812b010e0cd42c0816b163d24b600285a1003600642cd81c7124204ac04b851301ce1b64891482f8cfa0f941f1840d034e00142d083df0d7615e4b1281c712e119f61f283e3081a069c33e8a190c2519f61ef81a71f960e3c1f283e3081a153c2ae898d0f4a084c0c193eb039d0fbe1b1859f07de257433e86230e360e4c41787a50ec120be33e83df034e0f94b12800500360f842ba812b125a16040b48fc3138d19f60d3867d105e1314490896e92bb0f941f1840d034e00142d086bb12ba1c6c417849d139e572c4c689210aba25ba490c3df1f9e0f7c1f196af0b023f1a417c3df07ca3f221f7c3e507c610341b181a700320f7c1f083ef0e36248434c838f12ba259c9ba95cb2e22289412c854f04ca26e44b788210b02025cb2989c9083a11f4417496f87be0f8c4b7496787de0d8c0d383df07c6273c4e6854f12ce25be7ef90e11fa5259e1b1857508a625fc8b18513010e274c10289d1284d25762d08005071e069c1ef83e327ea4b1c13e92dd2e2225fc4a9c55d1f9524861f7871b07ca0d8c0d3800507be58944618393124224b61c982772e21248600d89cd0f4a144c3b085750255230e38d838f11831e943af467d87be3f421f7c363034e114c00285a107c20f9435d8ae107de0e2634f86151fc50d8e0d38453000a16841ef838906c61aec570867d16d11cee3c287608aef460c17c80968713069c0a88453000a16841f083e307ca0d8c35d8ae112e20e2404382bf056a15dc20689e7135e1a7c2ad86152916424c85190a9089a276a2bbc5a1000a1aec0d3845307be15dc33ec69f0c2a42122bbc9c112ba28d4a458095142e15e428f4389834e0544229916307aa0dd41978389070e279a1c4c6150cfa1cfa1b1c15101160d8c4f083892c0e021a1c4c15108a60f7c1f182b5135e522ca6789d92e16276a1b1c7a50e360e4c1b192dd0aea461c13e876286c70e4c8b1808705760afc1b18389128a022c10e8f4f0aee03ac05496dc8aef069c22983df07c6160485094cf0ba213d683d8edf0872418a1c4c39322c6006404b96dd01ce4b021b1c01907be0f8c41080972b2e5b720d3c151000a27740d38a2306c6287c1c99163010e0e2415f82b512a6565c4db43898aee0f941f1840d14360e244c485570c26160427a4577890e27ea27ac3df1f8d0e261ca81930aea13d21b1c00502a227740d38a230e361e8c1c986210ec615d40e4c7a300320f7c1f188210b02025c0d5c0e70ced069e00283e507c605444ee840d1436259c22985a10e521e5435d81a706c626240d58213039215dc0438389259915de00283e507c605444ee840d1436259c22987950b421ca435d81a706c606ac0e48611141a10742bb895308fe160484c828308a60f8c00283e502a227742068a1b12ce1e542d087290d76069c1b181ab03921844506841d131215dc4a9847f0b02084c9b5812512de248417d901c8aef0eac3088a0d07ca0f8c2068a1b0e1a15ec91a89b70c66237444b92d308f627ea0e4c9890e1a1ca42bd8971143e02140e490ab0756122c10582bf22ea44c44db862b29164c3a0e4c9890e5225c40e4905e86c700140a889dd0b421ca435d81a707ca0f8c2068a1b0aaa00640c98579135a26f404b93a5143e540c4cd41ab800a05444ee8989072213d20d3c615143e183c39483e507c6103400c83df1042069c0c98579274a025a0d3c3e507c6103450d8615143e1844506841d0c1e0f7c41089890722025427a89530b0211fc84d87332081054600283df07c605440d583631312523450d8555034e183c30a8a1f0c2220845068085012a4a4c20e8953118611fc4448446834f06ac1b1800502a2069c4c4948d143615542cf85770746160c2c0873b0c464e1c30880872482283239dc21307be0f8c81e882120de0de404a808712a64b342458a1e8aef26241d184f48aa34214833843b1dc50d8e22981a702a206ac2a88577291a168400286bb11821cec1b148c18ab61a7c1ef83e107c60f9435f86c1139a24b42c0918f2aae272239dc55b0d3e1e541dd95a1124a2444add83352bee273c28988c1139915de2ad8795292a25fcabf8b43010d15460d5855b08a61a7c2d08005034e1aec1ef907f0aee15441f083e526ea06ac2ad84530d3e1e5438781510b4200140d386bb075a52344c5857d0e76236431283df07c20f8c2c0846f231e261a2bbc55108a60544a4694948aa30c2c0d5855b08a61a7c2d08005034e1aec1ef83e30aa21afc2bb892d20ce10742c089c920e218442198ae1210924b61ef907e8aa306ac2ad84530d3e168400281a70d760f7c83f83e107ca4dd40d584530d3e168400281a70d760f7c2bc855112e2072481f858306f2021c1a294a28aa3407c2ad87950e1e0eb4308892d1422289439d88d90c6626ec1f8923506f2255c1058551067e269239dc69f0f2a1c3c486891f26e2568439d832f010e0dd48b3492d8ab61a7c3ca83ad1182283c94995c30c6622f44dc891f2b420fc2460c3df07ca127483c4713865e0f522a8c69f0f2a0f1445588610aa224442bb95ba87a7) (q (ReplayFast.packedGroup 6 0xfe61f0914f133e001400a83df133a20bc031849729861c0c2264047800a146437381a707be0f841f18047119e0fe480680150b3608fc8f085d9125a0f848a780050a2225322ecc1a707be3d1a1fcc0050f52542404380150b3608fc8f0899d138e1de44d9404787c60054373859b047e00141f086fb0e062484502899d12d6271c8f08047136608a41fc8f6504a63cfa1fcca0523c226cc1f0914f13f21b9c4e3822907be250c7af85a70452069c00286db0b5e176412988df24261edc416951707f1250e1ef8f6292430104002870307be0f84a618497124124b6028896304522592490c97500a2269a373c00506921b9a1f1c92112c224b44b541d787c6522c0eb8994924324844a7804b13392486028804d12891b9e41786e7119f269c4ba81a7002a0f7c502806300a2393a373c9f5105e00141f083e526ea2484467839523d2522c373492d809e2502467c1f9287e0f841f293750dcf46e40d383e1125a1b9c4b08945133a253446746e7834e0f8415c895512822544373894e925b069c1ef8fa2924320bc0028921072a48d48f44921802a018c24b95d88dcf014437348dba68a255a226c1a707c20f8c7288e53089a3952467c04d1ca11b9e1f68e5087131b144b941a7800a14640d343638cd65b5a0d3c59f0b36069c2d083e107ca1b9c4b0833112ca4dd4a5b8363002a018c1ef8389119e1844735896c919f0e240d3896106c6005403183df0b36179c4ba85d51ce90e260d3859f0b3616841f083e50dce2584198896526ea52dc1b1801500c60954027894108a625b41f683890bce415a1c4c38906c60f7c1f084971f85231e002801507be0f8428c89de90d31724b6b484f8c5a2f34b58482f8a320012384c0632dad1b9e00280870f5a069c19795092a4a0014043946107e2021c8f4832f000a1eb4a84801506c601840d3896312c2013c00287ad0712069c19791331c4207b4114839512c90e2619789f50712069c00282b9094314644b04389800a0e240d3851912810e260d38005071214644b082ad12c50e260d38005246a14644b082bb12e90d8e0d3821b800a14644b541a7865e069c10d899d067a0d8c043421b8dce001428a81a7065e0f7c2cd83e10942179ca618581105e1b3410d8613067a26841c489ca89431b9c00281a70f560cbc91a9509092e47a40438709094121260028515043a006cb2480ed0256160497a482f905e1284043482f834e0cbc1b14709abb20e5210dc0050d9a166c1f880870f5a086c1e8870505da576a373c1492865184e3d096a889430ccc19e8996834f12840d38087067a2514026899c834f00140d386fd065e32820d3c32f000a069c3098086834f069c00a814900be0f7c1f0833d132a257a250c1a7002a052402f83df0b360f8425085e70dce021cb6e833d12bd1b9e19780050c271eb465044a1865e00143d484a11942021a250c1a723d200540a4805f065e00141f083e506660cf44ca8997133a38ec9ba8395129a07e4a1f41a7802a052402f81a7065e00142d0859f07c2522c1f883bb07560ccc104833d232e265c4cc9599128a26742bf80a109060fb4098804d198639f44d387a90c765e8c71d89831cc20e8c1d2897b0e4e26ac0bb81e9109e47bc2c09344881b21a494b891c843f1e1c3b041a7843e0ccc19e8997043e0cf41f083e526ea0eec1f1840d06ae069c4d28613291612844ce467d8566484a330c04d2dd1184ea45899e8943253420e8e8288a70f8c1f084a0872b1b341954363aed6001210fc32f010e0e144b480048393089c44a41a7a3d2266416789f282a31c2c38488d480331afc24e84fb03be471a002c15107c60f941b1821f08f21984002851d081a276c23d954a800b069c1b1821f0b42001400c86bb08f2198422981c907be0f8c833869f142e11ec50541c9803200140d38363043e168435d84790cc2114c1ef8433086a19f434f908505063b8a00cc1c90c26087c23c836300320f7c1f1917724aa4e9404b8edc843f0e5430983df07c6087c1ef83e320b90e560d3815108a600142d083e307ca184c1ca840d01161aec37389e6872b184c1b18611034e114c00285a1072a1aec33e86e78d3e0f7cb45467d946a107450b439582a20d8c308867d072a07262ba83630c42072233ec9e1083a276a1cac61300320d8c9d281a7072a025c1b183e307be18849b94395872a493a309c363034e0544002854d0a9e15741c494011dce27841ca898c8a3f1c6c1c991c287df1b0419a86e686c70fbc1f283e302a20d8c4f1840d034e114c00285a107be147cb9a861324aa1aec51c869f20f1184e1f283e302a20d8c4f1840d0a3e069c516854f140a1604467451f86c6147c5098613034e0f941f1815113c61034516854f002a0f842899557140a533c02f83a08a3f0d8c1f283e302a2278c2068a2d034e10741ef83e3140a236c28f43ef834e0d8c1f283e302a2278c2068a2d000a0f841f78a13083a19f4b9a8a2721120fb4502467d931e006c1ef8513025625d4afa8a0487df0d8c1f283e302a2278c20681a7000a0fbc309c44b034e0d8c1f283e302a2278c2068a2d0a9e0f844a1965287df263c00c83df07ca025c4ac808907de184cb9a8eda8c270f841f183e50b02555a1f7c3df2ad50e26463855b1092264a1b1c1a702a20d8c1f783890cfa3b9c4f0854f0c250e261f78363034e) (ReplayFast.packedGroup 6 0x2746002977c939f0014bb249cd800a4a324e5c0052f3d272600297a0938f0014b7949c5800a5b3a4e1c0052da1270600295ce937b0014b1f49bb800a57a24dcc005296126de0029612936b001499d49b3800a53424d7c005272526b60029328935700149ca49a7800a4dfa4d2c0052545268e002917c93430014989499f800a4a1a4cec00523e9266e00291ca933300148694997800a46723b3c0050ecd2656002916c932700148a8498f800a452a4c6c0052279262e00290ec9313001486c4987800a435a09fc005027d0076002801c8b4700142d149858ba24e8a372c5d1090e195c3bb86e49307174c673498181ea1a04a11497f9ae60d524bec7870cf125ee0fb8790928b082c4a248518f322142470c55511c125e631694aa92eb0e4c960497386fa33324b8c79b1a6d1d7638c875c92df082cbb1496d81424932485c90b2eb525ae1a4932492cf1a445d4496584165dca4b1c13d158112de248979a8313062425b4961871e5c42078c0f11b99257e0788de892bb03c46ff495b81e238024acc00523d5255e100923e92ab15f49a449518f2a55024a7c341204520a6111882890030ebc40042dd8da20b724a6c17f2c75252e3ce956e9293355c7604947892249523b6c20b0fb21f7c8a08863123a1db44a2c2b30791250e10c858c92831e94961492f81e2376a496c4371ce50f460f683d0924308449724217842e468246dc0a12ee9021e2ea8209067a021a467cd730a35231e2a9892e90d318acb96485186f25d421fac3f5125d0f4e36283d290931afc428482f8ffe217c1e0482d8e321d823d6c36b03d64d341b64709800a0854384805b27224a1c9834709800a03a48fe80a7250d1b9e1d48e1e8d931e143bf83852a660dba308c0052e5d11661f6888f116211643bb95108b4336cca7c41e3800a078a2cfc5012491125605584948b371bbc37b87908a4b071c290c077012d13e601485b3048a50e2250c6650cda5e12229d2491e724982226c63b169d0f9636485c687c71e64a3883c287c31ea4381867887bf3f1ca0a8fca874309348f142ed800a1c7c391979e84371dd48f241db9b2e5d820d3cdaf011736a46fa8a78810f1e7ca3940479b82373a00dc48b08fa292a00ace5f082640ea002c005008e021c0ed82bb09420f8c2298087008e076c15d899f0436022c00d948d07c600142888149010e011c0ed83bb0c9200540d396dd00c602a442441a7810e011c0ed82b507c60fb499989b90b02498a045c0050a2a021c02381db0576268200dc01b0292001428a812b010e011c0ed82bb12f6086c04381a72bbe0f8c22980050a22069c1ef83e505da1ad40458ba127f61c0c2c088c685db021c02381db057626aa10dc087008e076c15d899c83b70f8c0438047034e00140ed85110a32145410e89fd12d627ec09882092cca21843fa815502b2043c0888041130a02541d181cb1c3e160492341db808e121c00285190a2211340438047034e16842cf83df0b360f8410d908712da52dc1f682ed2cca076c950896506924032176c0050a32086c0239087010e1e7c43188f90cbe17544b0421b808e069c04382092cca218c47c88610fea001428a85110f560f8c3cf83df07c2086c0ab81590e12043c096813127ae256c4e681110cbe1b341a4832913161724b61870505da160470f421b808e069c04382092cca218422683df0082086c0288fa3000a14542888087034e1c0c4a689a3134213e41d0444d88a60f8e04380471302011c043879f034e0014226948b0a42253c4fc8519090a02841f197748a431134a458087008e069c002801507be0f8428c805f0a4a254424088690a41149600285190a22011c043879f034e082cbb9886124fe1fd4292935912d917660269774889b001400a851900be0f8c00283df0b360f84308870306925304b6b8e21133a271c11489b2810f021caf9800487f3082491294b88437069c00283df07c20104a6187032021075e209900c82fb49d40fa8932808f086c373804707f217640be800503ae146446741d7802a5264373804707f2086c2ec817d002a166c11f895903ae5b74a7c83f1815209d4a9d41d7800a1eb4490417d802a166c11f882d12920fc44a7801500c211341d781a703ae26544a8912121f615fc132809903ea252c4178941025e08240ac87f10f8a16040be88da905b00143d480150b3608fc8f08921010e0ab441689b2924354fc00243f1834e00141f88087128e518411491b9069e388a384c1a725cd17662ec821b07f2011c00a86e70b3608fc00283df07c21c244168061124120b600280150a32125c031844c8e13069c00283e1138e253c8a791e113f226cc051863304520a6c416884526de14444fe45d9905e166c2f38a05002a0f7c1f08708843702e41fc8047002a1b9c00283df07c2018410d89c70bb2248630887032dad18460d38e348bb30abc15c8eb88437005405c806107f2011c37381a70bb2271471a80050df6184400a80b900c2069c002801b07be0f9410585110a32145410d89fd13f659040ac86c52dd21fc409588b1291a25cc4ff45d9802a02e403083f9000a0f7c1f085d90e065b5c00282b90c230d3c04345d9808e005405c8061034e0f7c727444d834e00141ef83e129861c0c72743f9808e1b9c4d3899707f225144ce81a7000a20bc4b082070a2218444d1894d1bc1)))) (q (q (ReplayFast.packedGroup 6 0x4104bce975ea5bb1b5c0a2832b05ca35ca1b4c3b7028a1b5c0ff83690f214b5609383e8a59b303c618833518d14b267de8e37049a3cea961c2eb05ea0ca2960c1450dae4082959c21513752bc65708af0a54700fc4ec529b8f461d7a0d5c7a303554a5e1a1833b14dd4a5634789caa52745f41945281a2fa4a02925d68b24963c6a946d6e90822416c78b84c920a54a2652c804d16f14a1e540804d187949fe2658e728c1b18342d141fb83e207ec0b9526da39a4e22934c0a7014a26ea8bac79b0dd51d163a29668935f1e14934408f81ae03744d7808f22e949a6306917ca4cf4f1427852659c0e1c9a931c7a30ce5450e0089142a49f4434924524d8d1a467a920c1f103fa03924bec77d12f948fe512840aa46342dc11c5213a3ee588c0c85209841e07328fec6c116c547de07080d903fd47d68be879086e70b3c1b951ef86922adc38251ab87720a948728035235547ae01a823ea10f004484351e98a26101a8f2c51123c3289420351d58d9a0d2430951cb8f425e8a8e0d1c1147d471e31d83b90f5227443c851c1866629ba8dcc333181d46ae8d6823ea3473b5476f84131c214686541869f1501115e2ab8456a33b17f438f85a28da74b5436985a2a333104c829905b098a41528cbc59722a1464e2d79322a31f1a348c3c105233d460e78690150996406a8c0cf211c36104c78b517d8daa1b442d15175930e07fa2a4c9df0a9145b63038790a2d71eac2c651518b3a1b628a5c4cb20f9450e00b8146a27b04344ac47538e921d4c3c851018dea1c043c850eda06a397c2089030a1c707bc0fc8dcd02e5436e4c69092a1b307c40fe80eca1af08340e550d38f061e3c33950c3a3ee046285fd0812a1a39da85cc7a9156e42ae4e88704a153057c0b381fe802b005481850a5879a0f3c0f792c8a1471d843c285c713194286a7a94f2a12f43c489b4ecfa12e3b3a84fd093213b1e14309509b80fe515284cc6cd0e09425e06280c11cc5273e0fa81ef139e072a84ac5c32aa5270e3d189c30ce50c8e11385df0d1e0c8c70385a2a1271ad43d0875ea11308fc4ec898903fd421e00989daa0bf07d482bc1ef039d41063c2877d0e09070e0e181b703fd2c8e3c38b230ec1408e0a381fea03f167c818501d819229d27e9c5e31ecb27444c94f4f8e965e12284c509080d3cfe01385b128113cbe10a80ea80bb0174795c16102da07fa77acab714093ba64ec81fe9dcf03fc00e4eb98e621cdc7e04eb783e207f40754e938e3a150a742c77f0f1619da741c19103fd23562f688d49cff0aec1588c889cfb0acc5fa4e7b8f6255f2735ca8915460ab453a434ba4c20d2c2db85e8885f1504303842e9cc314fc4bd4a31869617a42db8a3092db095c1e4476d8eda25b2138c36904e1320615782b91901395638c81909ca314642f54e3b876a0bb43c84e2381d653a408689aa934b062c0b2c187003905760ae81652c46269404b81af2335384e75a8fc7086a3f12700cfc71bff5abc7e74df5adb23f0a6f7c13d02191db619882290ed937a60f792949bb70edc09c81fe9b9f5194b3e4dcd823a25626e0c215015207fa6d9d1032d65148e1d7812f0a4536be1a3967887a30b3c1c283d084df09bc0c592b2934b588c4d280969b531e4451294c69b37157c6624d7b83ea450c8628d718c7a11d26abc3e7207934de8e48d35aa8612f2692d5352302549a680c1af03fd33de78f8f1d098a3c924d8c0a10c5626c2668c42b0852181c2a34ccd932a188a664c6bb19921a1434386670cde1e42664d7310d7533163ca959e827705dc387813a998708141bb97b923bd328615682af1551130634684c0992b289420446c3a3461aea251c4a30d8613ea5edc03124b52f362cc85e6976f0cfc5d64a5d9546297455f40098826094c0044bb38ba217545c24ae395c62f225d4c33f19912e96008806096d30e9c0e74885897e1a2438a87608a570ed43d2871b0b79115e0bc841d088e221444788bd08ae1dcc29549fd840e27f240ac6c5267e1b2427e8683102a517a5a1c5351e5d2cae3d1930a962f159cb9c4ae3974a2ec2570d46315c60de45724ac19346279a364c6c52af50f461a286c92c320ca43be83d08d9f0c0c3674ab78d5a168a54fc7a30c4226f433b4a3b865e2f6c4894779992a345c6248779198928e634085a90e6617cc3538901103e03bc0054a378f3249f251ac4431f9d28ce3cb86151ae928b630a96fa9457080c2b08d249453106c097932e944f4b844704a2580765312511c089101928860c787250716572250fc18f0e4a4e5c25e836e94374f5421686070ec5286610691bf0395285e059801c942b07940ac4a1384da168a1b9c37303fe0a749044a11812604fa407d52721ce5e62004c029019246649f640018002002408b43f7901e0fda507c5bb0b7200fc00e4a0d8e321d7a505cb8b17322ecc5178bb6940f1e5c30a9356940b1e2c3c0870493ff0fa482a49fd814204c40268459214927ee1d481d2903316ec2f345bd8b7a5d72015c5b300560a2c1fd881928bd27e624e926887eb0fd41c44005800a366a4fac0051bdd27ce00292ec93cf00149a349e5800a34024f1c0051ae10b2e00282ca8e3b001438e469d800a1a724f0c005153d277e002928893bb001455b4113800a044a4edc0052ead0486002812093b3001497449d5800a57424e9c0052461) (q (ReplayFast.packedGroup 6 0x155450343ef8f3a0fba4c2c79b13092ae61a08ab88f6315843d84cdd9b4a369a38fc71f289909be056826e982b0ee46e04bd1827236ba58bc7a5162d1a4e2429232831b1a4c0c64ba9844e4d22186c5c30f210886110830c88cf0804233484f856a213a3d3c3b10f4d2d8e1dc8bd0844718b4695406d844601b2206c2b3081928ee2a9921c936f0dec9a947b186f64cc23c7c4d5278d1de64e4899b0b8d152e1a18aae892f2ea465683391a4112563d8918a877f36646138a7905662fca1b3ce6b055e0ae463d41e38d164f5a0d5cc2b17da3044a588c2480f3125c0d580788313018cad88191233501e69d28497043a1ebc03c8ce90cea25f43c7863903c6474407695d9012a029c4cf8113031215e416c89b683c7125c03c8675050601e467486350c6e078ca1f90b883c752940168497043a01e467486752bae18e43c7897d274a1ebc1b385170226078c0c4857886cf01e4a52802d287e125c10e8ce92cfe18d4a528d932bae0f9c6c4832b14762c7a03cd3a5092e0d9c28a85e10de201e41df90d901d2442404a871d0af10efe03c82830ef101e61b38703043a146424a86f90bc214549d284972b8e49c431a807929924c4404a91390af2152cad6974504fe0c2203cd5c70f1e125c10e83670a32125438183d5246a178490586f90de2145428885c9274a01041f395b126da58a43bc809501ae018c095857921f2408c017818f0a6601e44d982c704fe0efc5d090031ef65a321dfcb19077e38046e3824323c62c74b0a43bf9c022d441df8b6308f630545808af5145e2bca60ac333180a57545b94b6398822bf460a8b7b2446312a5a8cc29184a2fb41f6847b1a311de61b3851928710d9e24b94bd24ca52f41b382830bd216dc9d28497043a529475b95d7005a44248ca94390a26145c4b38e2286cf52f42f485b719f248d45ed83e7274a08743bc80850122035ca07910906ce06348cd8f2b00c50d9e2f485b7268a2624810836723351de6a5e85e90b6e125c3d79253246a2f6c1f3861d294a575c7978099005a5264a1f83d505d6018c0f189ab0a26145c16a8bdb163e32fc5a892cd16ea4c4c3bc847b20692d465a88bb71732324c23d8b6306f634cc19c8cb496c731c466e942719512d467a88e131d9a090c5a847798ef2310c6208c2516c6300aa4cd499065552f6ae385b50bd150ae2729356914f50ac4538b58a72b262419451ada35a4e5221fd035087e3b32218c43122ed49b693685e8a96f0bac1435425a84a1862a59d2c3050d41e62639078a96311ecacd54ab9d6a3f1c2208fcea94f0d045bb54a3884e10a42cb949f802208f2a4dcc53184e0d0457f52958f52198c94a52e78cc619a42dd92e6a92b522487c4b55867e0cf45aa548d9cca3eec129904891571e54455548ba2fa0caaa43d015087e3b12823cc53208e309aa39c3a5212551c61d28286a8c74cec0ff4da58bbe09241218da49b8f38041218f589b4f177c6e382451b4d3dee7bd8e0105163d1a999d33315fd3d467a882431f6d2c7619e833116393cbe6c98f2f0855518629a946a9caf395c7d682532049517e5bc8c3f06fa308a934c7a90e092e665dd83391731401e8038fa104a6393263cd5312e1918163028f3b04963ef25c4cc7917113d167a28fa1048e401a5f2c21524d24a0a5bacbe516e94cd699a8b3ca37346e4584545b9dea19e20d5c621035550fe24b943f0506571c33a863728b531e6156837d06ee31e25c4c2ad17120de45cb4c21981a316ca8e8c4897cb2f941be837718412dd65c38b7516ed514e16a836aa89b0b5c1b6543f892e03a40b89439a94a029c03154338ac24a9e10292a6a85b10e473652a78f324a9aa13c6332541508e1bb8cee8c1b266c30651dba0fe476c67b5415820a267aa04c13f0a0200faa00c10522154ff64ea9648a7f74db438e842c8313475c0c453f5858e4e329f6c2d313354fae16989f08da71b4c3c849f38f5227ca9eec34704714f5e344810ca75318ecb9053a180fe10a29cad0b70479499614180e8a29f06149324495a29e5ef424a5393840a0f229c8c9d30df24a6a9c3c71b25354dfe3c38762a6e7047c00e526583ee25ec0c1926487871e741e1537188823b3229cc3b50a714d5ead8812a9deb18d431b8ef4a69b089c11d93498bbe46b2975d4cd25d54d1e2de923ea5d7549c9c4840496871e44895868d16864baa5b1c6bf16c50fd66098c01187230dc1fa8c34a5db4bb4598833f16913cfe2d38f3ea2ef41ac8bb8edca4bf397c1268f4a934b3d1c1268e4e831700c492f93af291216648d68ddb0316277c00e81870e4d14e603189a51e550d9e29c916e810707cc0418988831b0d9c08382e0831706340c58726a68b0edc4c4801d03fe041c1964189803a51540c453418a2a15e299dc9df1ba14cde00b9454a66b30c419b8cb4a48f491c9045333984e0ccc6024431887e10c476b5023a336408a994c2cf2b512d161a08b44929f04c44a753258c765c8a991c9d11c754c4e5c28b73066a2dda987d0111c9e105480b530bae520caa983c989130e0d5279fc24d1e7d4c1657e8c4906823092981c5990d754bd61a1833d17754bbe03b853708514bb61a1833d1a194bae30387269e9b00a40138f4ca5d310ac89b52e7876e168c8be868f2bb53cbe797936ca5cb1ea44f9939d0ce61c1431a8ab68a13289428481fea5c3) (ReplayFast.packedGroup 6 0x5254aa183250efe146c2c68565031132ee1f3806501c601e42f580630066037caf6921d1f4626be071806501ba018c8cd802f0066035c06f948906aa32ec141827526161dfc3c592530b1a4bbc4d74189859e0622879c32f072a2c720e0c1c1036a07fa821cd95012d2c46b8a904316220ab459c50c1a44e367283ccd9d19ef476c67b84cb20f1410e15d96e0858320cc16050238f1a1e0c3824f7b937211da651cca327013cbe75684269d073cbca7c4e619cc250021e5cead08590ece1d983cb070e3a0a51aceb5146a3f2a7b3d3531f891bce30186070de62b4a7b2c7a10e093d767bd8f209d5b180c8b64be397c658b26dcd6292989324e301860722012f8e2979624968714bc25d4aed9db210e482e46fd841e4daa278d2fd279619048b442a1845643cc15042b1a2b6188a071c3e70dfa388c649806505625dac071936d2b6252244d584f12cba36e441085110a2a16048789439085636741438de70b3a0c0c7b4919f0aba476a4edc6512a591bf67118c9300ca0ac4bb580e326da56c4a4489ab09e25b54031802f072a2b440208be3050209dc4ed85c9297e188c2f386fd0df216645768b4d08ee36e428885812e86327c12194d116a12bb6ad8871928ca479c3b082e128560c224edcbe32ed65b541ca89ab0b424f0c23b8db908f214442c084f52e860944a968afd284e2ffc5f68a2f1851168635a87a10c3e42aa278c9db2bde2bb2158c063005e56c403294891926038c568936d1c4617ac2d082b126f25b5475689132e8e4304b2e85890b0243c4a1c842b2c520a1c2cb859d074a0e2c18191831b3a143c27886d905862d0a756d4f310410ac62d08e230bd6018c01795b100ca522464980e315a24db402093792daa0ac448997472cba51542c097429d5715ccb4c42b1a6f25b545f182810c1e17ac4d5930b25ba39ac19288950d7a17fc30f82ef08ee36e423c85811bce3da41588ae92046462c5a882431d5a3aac21c8f668b435224649936d00ca075491985a129f2244c13b90c09eaf304415a8bea99274db464982f505ca52246d194c91041324e56880651c46324ca448be31eae1c0c30f83e505863d927abc6230bfa0b0c8804ce9890e11ec6234c9f9eae3d7421c8ea899270bd48b18e2300ca09dc5d58be300c600bcad889ab29120b9417a85eb0c1e0cbc0718ad100820d54a4c930b1ae632ec9c486bd0f0a45f44cb836d0bfe11dc28d8db90b025a6423c82b199d2327c65190431736324c158862b29fa321a821ced3208610e48244ca38bae462c6974c9f855a408c5c48ca31622253c64f4ce9a7f63da48ca915719d14fee5a89381a31630b2674cb0519d231928cacf69232a455e15a8bfb15e62fd4a338bfc9b930ad4a9440e3a6da0194711950301c654348ab93531f8a018c6e494bf2bde10b4161919b0a8243d26e4d36d00ca540c071950b2a1a4e048ab8fa326a63f1403194890b4200bc1ca8dc923364fecb149439085e14542cd944d16394feea44936d27c656c422e83e527f6182c211828707160e8c0c853fb80ca52242d0936d085a274455b85a327f614f40c7869727d252da955c77325555436a85936d00ca018ca44802f22ae4d4c7d18fc526f253cc489550ba2ae4d4c7e2936d05ea0b94a4494c91b4554266a28b41191632dc1118d04a2af0194a81936d22ae124ca2a5157aa0e540a6d2c3551b4a455aa83c581258d4f8e22d93e329dd540e032936d1c2652aca2a8e232f7a2f8c88154f39cd60c9430594b6a3eb0edc8fa4b25867a0cc45925097a6be425aa68d4272a59533e167950aa993375ca1f5353a6a63f3aa62c8c50f2143e65ce8bb515d62f541118b8ea173187c8be94c09ed343e485c82bb1ed1492e9259069098a41c2a60c0e722454d4e21d8eb4980f0fb46038c2906662c028dcd1b926693ade1348eb6a46b0e9484f52238d9a269a576c9db26a648d2574cae9160a488c6164ae995da2ba2a5fc5970bcd52f66149569184952c68789236a94b0bc49ca543986020bbca1c82869b3b3674b785499a6da56c44ed96d4a89b1604b165439a8724fa2a1fd45108da4fa287cd0f9177123be42c88eea87311b4a3e5427856a300e5f4833315e512c62588e9295fb2bf4601833318494cce9998c30a81f2bdc1bc8b08a6670ad45fe4cada80e179a58ed333163a32b419b8b34a7af305c613837918a94e966138c5506fa2df266bc37d19ad4d4e3568a04a6931bbc37b93459c0e188a998cfa31e7a092c7e64be381ce5a1a5d3cba717ae0de45da41f183e2072a5d9cbb317c6175c5c152eda5da0ac415e8a92a5db2b6c1578ca4a4a726e423a523593460aa25d5cbab246e039c3115233ab622624a44974913b5488e1a08c64a43b4bb4b8b51d1834626b28cad0f906fa32941568c66a31717542e88c2ea0470aec15a902317e22fec287885b17e943e67b482ad172542e67b482b11715408e15d82b51ed22ff45fd8af32c122fca7bdd083099641ea7a8d16f175133a63ce8ce918b13cbe9d88031275e02a41534eb78466168a735d17d139938ee4c483249c4701e403248db8f32236a6e3c68f064d370634787789b5f27346d3c6d10daa27249ce4da5872e0d52695c1ed039534663d48e3a8edb0ae43b64ce9868256524fcc79d13f127f624189fc909f11f442742238412088a218c479086133362fe8ccc940f))) (q (q (ReplayFast.packedGroup 6 0x15345398a832a3a4a9c52c49cb8f5e40bc8b646618506051e3d7807907aa051c2f08a670a2214543788db90cc2124433385811a323ccc1db89f12f461a3c38e92e32b82272c30494b7097a258ca64812b19ee0efc7e24f338de22c7458c82c31c4e43d44c991c10e3a2c941e9855b1e6519866dc81470a2a14442f08a6707aa1ebc03c931d0cee43f44cd9647246624d49f58b1d163244dca558e272e6643fca1c91c10a5e1982919c08527d62c647e18e2721fe470457e89fd1cf936e60a386f10bc248cc248858129361ebc8078077058636e2919d73d0f5e19dc87e86352aa5051e1ea81472a9652222a5c54b24655226a4c95512911554e89c8af0aaa3051c1ea954b9226550c28d5499a3c65cf2903c503225543860608e72828f0f5458090e1028e1244bca89131042481c8788286a1c3051c8f18b00828f52245808491028e0f542e480792f2a244c90e850f0b0244e44b18fc527122d4691990ff293201345a84fc59f9e43847e2548996021244bca85812272403a8f1c5812935051ebca83d50f5e051c0948573042620c48458cdd0bd216dca6f91e303a607341d3818522dd478e89c94c91226403a0a3d79507aa2c042c085e90b6e051ca4d891312c627349039663290e20849f48286828f2c0466e85810b161244bca850f07aa01e4a0c93d3227209fc00e893b2c46051c44a900f291215aa580ccf90f5e266c33b4af5a3c62e821e9cb0915ea2bdc58183d31601478eb74824923c540be2718b64a05311cc8ab80b3081532a6814902f0e6a409a58acb15067a0cdc6544b15964e0cc458a536d950629cc1bc8a7086cb0d949b64f139e26053c73251c1a38229caaa0cfc11f7e1cc47dd4f3b9e76092471b553f9d5a44a2a94c1432a5154de2809646aa6b33dc58e5533809a2be2971c9f1072a1a3c0f981ed03f2272c30492e29e033a740618f00aa63071c04b5529816659b2a92c737150554765398a5906fa2a0aa8bd01703ae393aa8ac07b08595436212801c81070c9c192917d03f217fc041550b83f2020a090c1ef02420732a81c07b03fd53f634797850611403e80790189df70acc19a8be898072bf477d928b180553ce2b8893aa993024c4e6500fa02a10dc80754c5ac46025aa4dd019202a110c762540fa81e2be287fd42b147d0d9e1b390fe9cfb39f46145499a8560d04a004b5da9362d7459a83431a41525634684b88a97525419e854aa92b291c19f8a5496672d545995489881e0d0c57054878c76474279ec26d2d09389e79e8243049e389a79ece3904923cf287fd0ff14e950ae57c82b315e5509e08f8766a80330bc1598bfaa7f700f44e653898c76279a9c0cfa31c9e09147a34bada39a0d2a400c09f10012cbeb4f81dc95e34064b9d901095c32b845788b3d06ee2cba207cbad081d4cd63cf90cca16f004c85b51b98112468a592d335164a46e29b6c6090e4d4d4ebcc9352832b06545404e619cc207fa763c4750166496a706ce0d1d8e3ea29abd4df0b454d4eaa18405299a170419552ef8c8a4bba986c327261a0c92977c0b5055548ce51f8a81068229ca6a7c5bb1a9d26964d29016a44f1e442de86d8a16f00440c890b6a40f0bac8edd17d064d4656aed918c8d532d1c2e98b488d47597c170458f8d52163c351518b841259928bbd0b724b545b6a43901088d73ab4215853d08d607fa8abc9b908dd32ee5ba8b9b1976174c207c40f19c20dec6994e03acc605941b541899c060622752c19f1d492eee68685d31a152e9e5dd8ba71a460dec66d50f3987e308c1bc8c12838b071420550c18c2a20727d2c37d254d34ae6588c2d04523212679cd051a920df45df4cbb96ea2e6c2e98bac8313268c35d861f03112d9e2639036926b2d9c49a4bbb974e0df41bb8cf296cf2d9c83e84411db92bb633891352c5110c62188aed22ed18f64ef93a08a4740cc81a84351d990ece1d98edd033e3a7a207cbad17750ece0d0819b1e3d07168b785bc83131d2c3a091f481e3514487340e383e634aa06ec1c5037207fa012c02500c70f9c161402581c6018c017803300ca037406f80792912466c0c481af26ae0c0417d82ef079a0c94012827507ce481cb6a85150bd60eca012c0e300c600bc032818905f65224177832501ba0c041e683070506466c0d793570986043c0ba8033004a037c03c80410a2a03c42f589131f4a3ea47d98faf1f623e847cb840f0c9e1ccc3408d0b168e32f43df96b508a2148a1d9c9132e8d06261f3818901c6019406e8063233600bc03c94891976038c03280dd00c6466c06f81890f5616340db854d0a2a05d4017803301ae01e4a44828323160ecc860976b2e8e43cc13f82750c7a2cdc90383bd16223da46dd95d508f63452860c06500f2038ca44808500820cbc17a916322ae43021d9c06500f2038ca4483b32ed645b21d9c06501c601e4a4482f522c609d41d9518b81c60a0c03280dd01be1eac2c680630066035c31e92ef1c01430658890c11ed118f623891030c7a52a265dc7030df20e5413f95ef0612063487a43b3a40e5b520c4c18901c6019406e8063233600bc01980d701be56c49b6933907aa1ecc8b181b71b4a0ecc2b28533135f4dd428d418987ce32ec03280e3012a01e42f580630066037ca4489af0312244cba3916dadaa455e13a94f88313038c031806501be0374017948926da) (ReplayFast.packedGroup 6 0x4a1638c9284a6ef2f542468a629e630ecc81c4eef9e62066c777532399ce462a989cabf0916356a7a8cf5104794b8e0cf81a11d3d4aeeb02939aa0e74ddc63350619fe23e2483989ef20c14a9e2ae855b170d41d683a84c521052f862ad855d0a9e2f8291fd4231a1d48ce2ad855d179148a60fc9252a3db2b845ba8a5d80a2012c52e51e79ce2131473c4ec39d8659928f1cb41186a012c55a51a9a3ce2212348d4652cfa0db41b586912a8d4456104862d2df543fe2e9865a87f304bc1fc50c7830a1512834c1092ded411e541837b14e140be04480ce9d8748a432d4e558d5e1d042de89969c9b3e147f6905d13de41a23c6c7850f161e343694dd18bfe37426e7d35f21a24bba6d3c347004933466e793c4976f17fc22f946295df0cfc5774bad859e4ca43c2836c96ab181c89c4b3396aa345c1a18b32974708ec5d4871b044e177c11d823924622ea400880131ca9286673b84431c2110262048a189733420c8ec8f20960339e482d84132105051e1598b708227044c28c8113076a051a57ace9f2d9a3b8a51bc43320650dc61b89312892f125c82349c583ea07f49a34495938a44520fdcb77011229ca0a3c1fb028e044c03c849515ea28dc58085171c4e06549899047127f0224ab58581127d2c0651b8113028e07ec9878ec52a2e144c2488581134a431a51bc113028e2bd424a8cbf146d2bd66d39260946f051c0fd807918f22de453a80891d890dc65cc833f06622e8a0fdc2830226051c58081fb0f46051c4de867283f7044c0fd8de9237e12540a3808500f209d413f867521f6547c9ce847906e249845db8af516ea28dc5d68014976f31e45ba9002975b144c3d784912ebd28de611945f187e29d451b8bee960301e404b807100e6434c8544a0f83fe493403d8cd093773e8472680c11d85051e0898147076b40bc5db4147828e0c04580866b028e0c1c1da86c38b021d921dacb010226051c08e9389175a049c24a80790bd20ed42c086c316ea3ed480183bf2626157481c46c395ea4e021dacb010cd6044c08e938905de059c0af826b196a26ec5078275016650e43c4414782260d2c58081131bd207ec67c84950cce19bc1da86c3074a145c5b28513043216048c38cf7028e411a361c1131602125433583b5197e37a487d81fb237e33e433785e90b6e537c87f91a906121b0c98187430e3212447978e270ad63f149899047077a15740d551a98cce19bc8d082190b02597c8f68e2716ca33dc82343b5960219ac1da827f23c50ed658081131bd207ec335866f21fe17a42db94df076a0c2498187430e321244797900e876b19ac333866f2342086424885812cbe33d41da900ea3434f14392967ca1ff145c0894fb79cbe03047664f3384325d2a767c98d0ebd3ace51281ff192a02bc00e4dd39d9e03140648e0e9b833acc7db80c31c6d2c060898495160237047998bb700f232fc7138195262624fe244893e9b832c0487f827722420a043108e0d0226125403c8dc1024e0c1c7d19381077e468480d4dc19ba619a43318de929fa27242dc94df24a637025dbc3a3176d43feb9e8b0185062c0257acaf51e773cec12782431c4940be09284089e67498436885b713923a126e3d17d24c137068b69461163d36e66118c3d180230fc5bc91fd18692c6e5ba8ba7081e0cfc19c8b1a996b09ac1b581f5141d2ede0928a1895eb103c5db83391732505c65a44098126075e4c391a8828f2bd424b41138f5e051c0eb84090c42187408985112156274428a8db9092219942c083d51b820edc9a997850ef1370603c8b2516322c7455b855b07ca39cc7e58e27080e4704009804d271250aa6dcc147022634663d7945a822710240a3861d03ae1ebc08984910cca0f5448983b722fa0c9c9a98dc08227051c0eb87af07aa362408995af12252d46205923f00220642576d3532dad272e85f91a3088620221dac3b5272e3cba4d2c405080e165ca1d46618a22101a204c14725ca051c9ce83d503ae1ebc489832705a627821e9c9ff1ce6104c83d41d7828e0f4c3308491081226942c0858b2e86515403f807b03ad269620483d30cc20f54332849100f21604ba1978f06ce3e8a330c14700f24c3c4d284091c1a29d2204c28307a7051c3d783d30a22102498795170922591c3394409a932051c3d7920300f2021463c8a7515f62fbc103809f081211e424885810b1630cc80793b308360d9c95d92d08813198457843d3828e01e41e9930f2a2e12442c0949b201e44e48a285970c0e1014204850121aa4f4a1e9c1470f5e480c03c83d308f212442c0858b27660d9c8078c790836308c53a8c3d18662fbc968879d041657c41e4466180ee2bb20ebc2c3202e393c28481d687a719d40a3c2c3139601e40a387af0cc60f5433085e10c3a145428893230cd62cac87a92950e3a27c458c8b1d1c4e0f4c8e0804d091239ba4e5c661028e0f54331866b0b921ebc03c89132a86272c2db85b9065648740fc8fc31c4e43ec23a8b509397244c1db861d139245f46e34661828e198c33587af139617843308dd30c3a27443c885110e3a346458f8b4d118a01ec23a4d1983ba102c00880b3169a11ca4e5c1470cc619ac03c86611c1a374c59589cb203634649c08a8115061a7c53c4d19828e19ac3d7866300f219841ea85e91ba6537c59587071c1a183cb38916d2702)) (q (ReplayFast.packedGroup 6 0x15d485e41bf837e0e5c8b181bf85020a0c0df8bab05ce02b49fe8f6903ce00548d1819b05f646020f3c58b09260394a039620837f0e9488a82e7015a079c10a90b9050605ac8c0801529ea06fc8d1819b1ed142e6ac782e683cf445417380ad06aa42e45d58283002a53d48d181e72ace3da463b81a1194641ea5d5c2e704ee2eaa88ad06904ee0b9c30f97072a4e0cb40b1828321f3085492094f521f10cb630f8355076e25848be9115012a024407080d9260e07fc196810703221c643d291f4a22b543c98550f9a97628948f4506984ee554211ed0b7047935a69768bfd18ce0adc54142e785020b9a467cd7325d50b9ea7b80ad22c60b9c46781db2db525fea2d9070919f458c17381db0b023ed4467835106921bec28a897f05060bec6f3497f8b023f2c23c897e919f16046b488cf1ad202b48b182e703b65b5ca93906905063aaa6b4c0ad22c60b9c0ed858105060bec88a497f8c1e0a0c17d92e32c5a43e2467c2832e9d0ba6b3a966a85cf02b499a94c32aa2458c99a80ad2db6530cb6393c70a1e069c17385110a260d54280827d04ce0994aab88cf2f3225fc6b982e92765233e984934321ce0ffc6b442e7815a530c9e385110a260d5428385010a1e06249d982e7119e17148d353c7aeb202c405a840685bf266416f8e2ca66b1264962c277242944f61bc8c1ca22b086c5d98fcc89b313649e35095819203147084dd386a617aa6e0cdd31b8112d625a913c9e2b1d043a59668815b3d240564eef833a068478a44b5933212d4716c9590545350e12382531c5927d6a468b3b0436094c777465981122dc2153c2a71a86155c5df42a78a9e15745e140ad85fa0a0405641d3970a022454040ad850602b2084c58119ed02b605681d30432556c07280e92cba0294a2a96d52a0d02b614180ad03a6183c1978351068e076c13b82fb0a2e144c32c962d2c4a160c2c090951c26187ca718017168502b608489e3268609dc31182a3054a02b410f96290b020a9a084c1d3068e0424a039403047e00d44fa410983a62b9c1a8832f0a2e09dc17d92152d961264084962c83a70a040e942a1a96a59620e9c2fd05060a840e9955b29ea5b5413b82fb0c4642849628da483a7074c0ed82a12806183c197911504ee0bec172862321de3ed41ab821326123aac4a68e39097e589455a804b168146b6173846c83a70a840e989e30c453f2664592791a89074e7e482a103a60a0c10e80e5014e52620e9c283054246b413b82fb03a6160c2c09094a35b3f240ed82a1280e08ec18d82770c4643bc6d24fc9844e177c1508fc9224b1eac37a93449f930a0caad82fb054209dc1aa831b0462380c89281d31f9144962c08585227627747e4cae71b4b0d5c7da49759f923f442628fca84bb0d6412e47119b1a025a150c3a50f4a1c4415089751b4a5ce4141954a9b4b449486c8da4a24b159c3aa85712daa4954307933520d2144414182fb2c4a12ec00b8b4d1c25445661d9581091629d2834c35525ba146a4bad34322760a9c6eb90f1224918463088974854f2b9c1418e1285431c443d2861f2aea0a84a9396d5054e16343b0821f03de1c6423a94a307bd0a9ea9382270bbe49543d285850e8e2e8c8d6917d03ea52a423894228543089c2ef95750e221e9489d8ae7021216349c081ef046608d413b82a68213089c2ef957524aa1e942b385850e8e2ea44cb96a5021242dc11f41099752187c8be831b0542469c8348109032201cc7094ae7aade556455d82bb15451c46307832f08f21604a8487112daa0a0c17d81d304362b9c5c68bb1222a2f12ac0d6d515f6308c61d911517dd1c469a18711093154262c5858108f21e94307957527021d842e287192b0214541a495952daa542417d962cab2b562424c958f975609f4b925589a42a514485a55818b021e94aba87610e324e042c58355063a08cc11b96d52b12124cae09580ab13089c2ef8499176e560614192c6aaff3f2c2638fc8a98353043a8878caafb06ccbdd557ba806501c352968708ed55e6049801caaeb1d043a586b1236d509e11385df284d55be53a8c23057e30eaab2d2a72071369685c94c10ea21bd46d24c779ed20ddcab2970f055a31daab2c2bb1ead48262c09208aab702a4a9d5559857a0ae4685555797362dd468982bd2d2d554690a979913325c4c15151a7932e263434b5095a806501c31193c32d0e17f470991a7077227d44cc8791006a4252aa5d1a72a8f3f2cb1a8eb4a27b0a8c0fa81f92279542e0fa81ef03955266a03823ca9130a944cc82a30f161e1c4ac80ff2d41518e4ac90e4a50726ac941523f80f6515266bd46504d610b2571c79528fd0d5e571923f19ae0d5c1bd8ae2a8c3342c6ad837d1789516e73c8415210550eea9382392e4200d423b4cb586d607cc65a5439aa160cb2a11d4230f21285e0578a16843f1e0410f473b8efe1cea823d04714b150aeb7c946aa66f12e48cf93372abd4d1e316862b17e146de5d48996938b18b48db496792ce27149a385332d7506fe0b590d6836706fc0d981fea8472ea432346599916351461a8d47196e18b42e986c10cb1505e2db91228cb31e6c32c9174a66b2efc6828d4519164cd455a53eba8ca2e9a85cc3b721710f8e1bc83e2a7675ba45cc84152495233e0b582e7119e0d524bfc2e7024a25fa21ad063086a3b7a9c0c98d0ec1) (ReplayFast.packedGroup 6 0x16c03c85eb21b208e429c914d0c0a3c3c1d983708a571604249851304e24de428b83d307d2036c06f805b08f201e42958e8321e209dc410452b8bd60b0c795863d258e5d0c64284f487a701e42f582710a2e08541e98cdd26f2144c2c0852b197e31e472b82a7138e0a0c13f8941200e287c1ab49c7ae4a53d4918452b8b021624249851304e24de428b80790bd60f4c1f48cdd042a2f9404880d9050609fc13a8987138e47dc87583070eca14ac9e38fab2a2e0054580871f163514ae2f583e921b2540c8f3907504a609547d143d380f217ac1388517042a4de42c083d316f230ec61a8cbf0aba40947d686512daa563c81343d38b02144c138937900f217ac28b83e90a564f1ca8b849706e215741e9452b8a2e09c403c85eb0a262f941f49379092602444e3815f0b02162423c821521b20b0c6e492a70a564aca6e4cfcb202a41ec642d0cb1b923212295c49317465944202852b1d492f961388be4a593029c9594f0f9f463da463b8ca31d92066c787514d8bd60c0c8c186091eb943662f5832d092e36747d7454188ee01fc2a0897a9e8b1d547a24c1596ea0052304ccbf1776175c2ea833119a909c61a88c1480fb01f44bd860904e1305617e851700f23e7c0b19311182a01e42f581710a2e08548a683e904fe09d428991632a9603b486c8709014e02ac4f494c32daa557c1a393dd28a636e41ab92c8aabf0fa40488b1708523802aa5d14d0a2e0fa40b19311058647da8a6c1710a2e45341f482f5050e43c4410554597662de45e385d317894c4603c85eb02d605c428b821503ea55141f494f5262209fc13a8513092616242c091630eca552c172955f20f243943c3891b2adf32ec7ae8ba6aabf17acb169559865a3f32aa5c1f51f6a41e487294f10ad541e6a819078aa8b145c03c8f9eaa0707dc0fa9502865b58ccb80832c973f2e7c886553180f217aa913c7410e96489a65bcd05196e2efcb398d46aa070414a815509844e177cba591bf1dc915062a0842caa07461caf1924ca98f1c64aaf54bb8f1a14329d9c3a313b94cee9e395889c8b0ca49d98ce69c873914721531ba636420c2d49080a63716942d39084a4cf43bca5d47838f064c6a278d3cb09e2165c99d4ea5880e5d7c00987191d4934a61688ce69a2f499c1844ce7864a0ca42e1920a996714dc9d042aba4920aac9779646990f1ccc85f42e3a30a0b8c0e7817f068e0b82642cc850ba2345c6598d29145e321a658c5d119cd321668a8c85196228bc69354bb8e3e168a5ddcca3177552d64cf950ea32f30ec30a8c3e9093212461c4f9d8c5a2f3a701c36b03ea07cc8778e031faa00fa7b9c181218a465c1e5410d83f2043450b49f59f763f847ef8f9d14723dca34ac69513e94dc69b8903c885f4d3421792308a7f4d3429f92309c8b38bc71b8e45147238caa51cf8d00d23b82a4ed49d2075464e1ec9192a93b420c7f98f8b14724202496ce77125a39b2a4cce771cda10ec708545ba66e50aa1d0d6e907422e62a1dc3d9209d508ea5a8ae4886b10d483653b38f164392940c2af190d46de3a587410c3e4a046e3868b236d09065d48240a71f081c06649a7846e269a7aace67048a3d5226cc4d902194d26105938f019505961b5826b02c91dd66508a8c861b08ecb90916f06191a5634a87748b8f1e442e3871ca66b0304750530b86464a02970c11b0ecd3dde7bb8fc0a4a73634a98522393a249a252eca5d15c11306a32836b03ea130283ad07520f5484e03d9252a3df4d24a0250238d5e1d043a591b69e8b187c3a890aa800f091c0034f3d8692488a777d5eb00493b4e3918f3c8dfb025437e442f80fe10ba40ac13310291cae3ca872a86e70edc1b94df5a1b237d2752c0e124250fde1ec83f68dcb1e6c372474fa0464b823a2c74f0e892c8e36691ee94371e04591462980ee286a302c6051e89189e313862911a537761e78ddd07991a5659d82531dde3a94769410b82161a547d550e1a1c23b72976c9d903a149761db925ca547084c4ee40f181e24bba416c7a50ace20b25a6cdd12a062d3285ed0bd21924a8c0e852eb8b321b44aed4fab92b23e9e4d190e493df3eac7d08f6f1f4e27bc7cb4767844e177c3b3478d8efe1e32932ce192e622662920caf317f60d045f651e98d3e36d28f3d1e71ce52a5619f8339152929aeb4e969715420ddc53551e188e611c4320840aa34f14541f45125857e5b7a0bec2650e3e268c172817ca22b0f9c0564fd9a1a242d4a1d4fd58e3e380c11b85a289fb1afc098949d09f93e7e1f480ac9bf3344c6fc8c669e0b3f6478284c91fc13dde7cf8fdd1eee27bc7ea50f9843e5a1a056c2b101592b16243847b09122b12730c5050a06398285cca1708e93956360812f2a892eae1338e2c865b35142e98d4685cf1ac44dc42b182e200920dfc74b1ca902b6a7b81bf05ce02b4b6b96db05621c04161832c93d352ec8f0432d843a124c2888661080a5d7c0088013014e2894a03852b0e3259240c842b1837e02b4158816305ce0a0c87c96d685630a0c05681bf2dae5b6c17384932f32087492094f5144a3254a638597280e0ac413b832c83cf1e94b9c41bf85ce49940df87030bd606fe17381bf03ce0a044f441e785020a0c0f382e7037e490489241e785ce06fc056955b043a124c07280a70cc200548d181e705f63da40cd918083cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x237419781950e1e5614aed44c180f218e453b86250cea10be23c88b9112e555453a440f8cea11e403c953d10ca225c94583ed14e90186012805b00c10f4e37f866f0bd50e8637c8cc8863b34d4668431b85ee46b20b7c3e7058605bc335911484e3004c030417d8c4202b205bc02d016d05be92c82fd05060bd417d91150cda199418d8271068e05bc24883a10b02379c289851721a20d341a883e70c424b1c13b82e507a605f418e8c151b710c769638695081e3d74217825306ae383ca168e64863709c41a6834707ce0bec88a86650cda1884197860f0a2e160424885131bce0bd413b82a506360c74a26810906ce1a44217431d877e086c3b68b7c8637101c18d80130d2a4934084876c86375d7c20387070026233c926810884e30bec88a866506364404383834904e20c7433683e71e921884197860f0b16160424885150a22379c1d082f504ee0b9496383d302fa13044678b752ac9130634a840f1eba094c21783571cbd10be5809181002a132c8708a6a881f2e9c00a8bbe87a70efc1e984c102110f4e18683bf0a7e04221d0d78f085d0c7613b8d24863709c417d91150cda199430e83e71e920d5418e831b0c42162c2c084911bce5e6417a82771faa0f4c1d0923f213607fa1d0d2c706ce005427a840f0bae2dd2138c2fb04e216046f3427185f60f9c7a491150cca0cbc2c085c706921bd4880870705ea09dc33282a50c4211e424885150a22198434a876d289a0e841b382710d222e24505476d971e2f2c5df8a63173a1db45da46618cca19b4310860f0922145428888cf02121a34926877900261982467d3a5184e2df4a198c548b8f1874332866d04ee0b942e343d3a90e08cc90b89c903ea0f4a2e3c2a51e9212441aa88cf22fa171c79794388a6730e461a855316f114ae8f3919920e912be101808903490f4e3468dee814b029404a83a3214109c67aa8253048e3892052c0a505ea0f9c13882e51b4650fc41040a59e92024407080d905ea0f9c138847900b601e41aa930723ee0b9413a89c71ae634949ba8e03020a267c0c88237095e14cc40b852b07a602924e3c2750926233c701805b00f2146c26189c7169e5b5c6d24b4fadaa005465d949c84e3016c0ea83552ab602a4070827529f248dc18f878704e10296b6a962d0149233ea9388ce84e309c44d14b1b8efe337a4f4c21d2d91271e2b887648367083c0e8811f0365205e3d28ece858351bc14582c1102d26d610e80ab092603b24c7c5551afa2f4a42dc6151ed60a2c7ca48498c0e14ec89447099a162f146a989731ab51bde287967c8cff008479f45058a0a461a325c7351d723f8a304cfdf0e663f821b2c68f06ca1e4210ac19b1dc1046e1ec80292ac50296682943d1f922efa047cead1b25016e052812500b607dc052808f012a435a047c3a30149016e052811b011e046c0b4811b00b608549d980a48237046c052809501d1046e08d8095014906ce4d581b28237046c304463d8f021e1c3af4609814a53d4904411b814a046c0528095250518160fa964b2f4d098613094fe8a731c6c46044f18b7a102a1e9c7652add09c618d8231282a1a5a075d0612071036e73990551dba41ec33f907c814b02949b182c2814b146406d8271042a0294054915f01da1c240b0965f04ea02a40768e451d05029603c80db04e2145c10a80a507d20f4c075805b02c2035c79593790a2613c431e85eb0a710f4e28b80a507d201e42f580db04e20854075805b02c2035c0ff93790a2613c4325860907a65d1c302464b842a18f6673965f0e111826075805b014a035c10a816103fe036c28984f104e24de428b83e900f217ac8088cbf219657b41418dba87a732fc24390ca81d7029404880db04e2085496480ec814b036c1388517042a02945f2816107d24de428994e913d21c244c78608814b01e406d82710a2e08549bc851301d205841f494e901d659744f480990e12029431e898f07a617ac6dc90cb2bda41b432585d1184118f61f4863c814b085407580a50a264de407481612cba145c1f4816900f22c5c2148849136a216c37b49b58e12263e10a8d288def1e9458b81e726f201e486c86f701ce525242dcce9197d21261f48b1e8def44dc925861f1b0918f6b9e923f163d182603c85eb01d214e69d785392daa32ac7d14539abda3be4ba343d38bd636e4af69747219612045f882b51849036e28c80da876f1bdc3778e07131e47bc32087410b3506267ab8c1c81b709c428b807907a60edc09c860900b6037c06d83e91e56144c24985890b0214e44da863d2e86216c0c48c3d187630cc61b8c13054e212242dc5eb258e094427a41898a264de41db8f2b02d2016c02081390a2e085403c89b50c7a5aec4e388210c1e216c0c48cf690b7314c6208c4d10b631424e3c51302d204e41db8b4f10424b1c83c91b716c918261e980790bd609c428b82152e9643749bc84930b024d4c18386090a565b544e38085050609fc13a8765175a0d5c8aa49c781ca28d491f92c68a5714acb6b4609842a5c9404892b304625912295cd9d1ed2157440443d384e2145c03c83d301be0fa429593790926160465f86091d0643c4ba14609997e1816b6a8fa28a57145c1e983e901be01e42f5827126f2124c2c0852b0c0a3a0c87897430c1213d2302c52b07a6160413893790a2e0fa406d80df02d2) (q (ReplayFast.packedGroup 6 0xcfc59349778ab62f7234bc56117b9136e16992ea885f4dc481a43b98e660e0214fc1db060e5224132827505f60bbc4f191db05ba0094180829f12261eac855851507d257bc4f3811f2aae3cec7db91c0853f076c183948904ca099c13a82dd004a0bbc18082fb07720a7c4f3811f2aae0fa4801429f8f161e1c4d1829f0d2e0404b2b801d26125024a3643b983b64d0c17d81230a1e13a44f396472bde545c57342dd83b60bbc180830700fa2f4c4bb82dd09b609dc13a934321e210ba16ec97705f60c1c0ed830105de2f4c26d96172f760094b2b82dd16361d9409583b9053a1614875497785f60c1c0ed830105de2f4c26d96172f760094b2b82dd12ee2c6e0ed830704ee0fa44cb8ae7242a5224aa885bb2a410b7638a82dd16361d7c13b91aa89b70bbc180812313ce518c4d6827704d208d43b28ecf0b46136c58d4bd39346087cb7395fa92374bc448d4bcba00e09441278e66973b1e7419f82b928f526f631089c2908f13dc89d425780a208243cf85d504ae211a3eac7a10d6a18844de87d513a619ca5c4c6692212537c4e885e882cf016c0b3815f29892da6056828689af135c8d24b4f8bd647340894ac182d25bb24fdc03100c126861f381129317099c16e8eb6928f14bca284857848a0a2c5f7482587ce3fda3c6cda704711e0e03c91148e9b01fc02e45519fa22c043a695272aa209dc13a8b010e9a25fc6b285508e9b350c7b64381a77a0d64412885707011d0e1e5801722151b9e15f8d4b12c90caea6490c906551abe1a08c2a893f18f493141f78efe127a0f8c1f703e11aae3a687430d6a59a22bac74d0e865e149ab40cb8416032a2b7ce77048a3d82201d129050d0ffe3109390875301e48e683a780ca044a0dfc169004901f63d281bf074e01f420186f90d56278203ec1bf0aea01f489342ffae424634339407da4aa0e9c2b78947037e0bfc2c587a50aea44bc1d49477259e298ca4181cf0ec64b6c0bf807d2a3e4b6c9db8a670b760bf449d82f1065222141ff856b201e125cabf83bd20c2153c2638c2b190632bc1148f5a8adf0e9c92a81bf05fe162c3d285750752480c0e7876514ce33e42dd817f15810e9e17f8575074e27ea26fc2ab21690e9e92a83a7037e0bfc2c587a50aea44bc1d49477039e1d8c31481f513b211dc200898c880706fc26f43ff9e463c7c21b8f18874f49541d38498876f1ae45a743a78aea0bfc37341bf874e49542ba82ff037e387c3108498837f15bc17f92550b161e942ba8947074e520c0e783e703ea07dc0be861f13b2100c1db81bf0d5e3dea1dbc3b707fe184e173847687ff00f423083ff29165e149134403a1f2100a2b7c2ff24aa162c2ba85ff218a2da217fd25505fe1e0c2ff90c50b1615d41d4828303a1137e2ba912688074e04200847685ff184c1d4856f24aa162c2ba8125257204a426f82ff21924bb43c1861f0f1a100caba803d0e7642c23c6c0332976146a201c61f0c420ea42ba92550b1607440fb92ed0f4a42f428d95290f1a100c24c9381211e262a3c1c575060e449a17fc3a924aa162c2ba92b90252049430982ff012a06bc049942707d2007414187831342044c28d95290931184e17f83a924aa162c3d285750a322e2435a94fb0c261d849c089950b72009414190bc85ff15d417f912721ba05f25c4c6ef0e7503ee07d91f6969f1ad428d44df8f4a15d426b84df2351298e8a293a1039902f60f080bd0351282e50b8a0b139928b60e682f703a1282e3c58f3908ed186e3d187410c36198c7a79356938f124487e49c1857e123434a492b82f2486a467c1c72b6d22fe19f8fa8916f0c641139342915f0afc65889648d27107434948918d0203d4861484785760cf41e4477982624d623b6c2090d7e0d04a14475d916e52b237fc1312e051bd6315847d14591a761a093228d2b081c026879d06825decbba4661814244b422c87d88b8f5bec43287e1112e546c068453f804a03a2076c05b004a03b2293c5f304c513de02d8024899f0ad4ae6897889832b4c2f1869d1b15125635c875c881f41bc82e843720d50dbe3c0937e81b701e41b78a7b01b6144454040db8f5e19cc31a86370c4a01e49ce951f159229b433a849114ee0dbc53d847921a6103c541849501b629f224ac795076215fc23c841d0aaa4b4c3868891112e237445f86c1248623842938a6f02ea296424d9375042636a206dc50f14f2156c24a8a59030a084c9288569192a53c421583e91f962e9406d44958ab61a7c24a84cf0222144c51f44958ab622bc40388670a2628fc4958201022229cc8ee9163070e29c2207c079159229b453b849525a6103c53e449580f2270453c863514ee2244443840f084e29f42a7841d088e0214217c3e91041103e2b3849486df19d423c939d2a3e01e42078a810f5e1244564867314ea29dc536836f07da27049458a79112622d427b849b093a29f42c091f12c52515a207c0790f52480c53686730c7229dc05186350c4a27cc33a847914ea4a845918a6e86df01e431d8a6d07621e043128a830afa19d4a8f8a810f2a1afc21788dd06de1c3c52c8a712c1e103a217c079150218e453b8625085d0dbe54086bf0f2a15f442388dd0e1e29c486781831502572c1c68a6f032a0dbc0999560881f01e454086bf14e61e6431d8a6d076218e453b86370c4a15f49ce84c1081e) (ReplayFast.packedGroup 6 0x192436d92650bca16ac41494911dfe3ca415d86911ead070e09f82fd05f61c446d482e501fa3c2413a86810e6616a478c8ef721be0d64005882911ce2404a2497aa8017207c0778681001504fe17e82fb0e2236a4399860f05ea37bc1f482751c062ebc09f87651c0e33dc348962d1e36194c0e180791541070e67f83591ded04fe6f78baf19fa14bc70f82f505fa0bec3888da90e66183c03b852f1ac24f3c2ce93f3027e45146b383e9012a070c2348efd1c4a11bc6b44e25a53645740ed41c38586070a70fd14500ee025c707c0ab043a03b267ec275175e380c6f783e905fa0bec3888da90e6633f42f98a3906b2589478e87110b523c6ca478653278220ea67ec3e91ded2ebe17d82fd05ea36a46f782751c0616041f487110e66183c3b28e0719ee1a4478f8ef706b215742a78baf0ed633f2703ca391ded380e6f783e905f60b947844aa19e363bdc15883591c3603245504def9b520bf417d871104ea37bc17d82e507ce3c226f7c4c314720f9c77b4dc98b5250943534da985f60bd46d3c3e71e2126a68a0884313511d763ae95689b4b0d241ca4da384923bc26c6c1a723d237e26c5c0771bae15dc5f64d5f8b3e00526a1c07b142e10aa095c3fb0b2624e207dc0fb025503f607e84371a860f9c83d4d4b81ea1a04a3c4d4389c2350c07e42cd81ea1a041664d438866160483640fd87ce418a07dc0fd01f65062495cbe52415137e2a9892a83fb02d426f408f83fa023a258c599096134d61dd8cba995f1e9465749c78f5e271a3c6c0310f1934a60579768830f061ca294d0187b650ea11cc23f0b323e9c11c405983760164680418ba762062a40ac81526dd11ae3c5846a99c726e48144ce1a40e493263bc3bb18ed337e19f8efa99bb04249254cd7a1de335a597c5b9165d11be24886390f5e11bc23a84b703fa02bc34683cb09a2140c9f94cd1831e1c94b424ccb891611fc69d4a2788fa289a65dc36700f25b52657c7192cf506ce04a81b2995719e40b78672995315a41c88a1e992b1884610c3a51281109e2169213084d30563cd87971ab91bde37b914896b308041018205148d191e02d80252c9117ee2fd86468a7f016c29f4ae1a79e14bc2ce8d5f097e53540824a5d8a2a17aa4fad4f111c927be84380608c97009402d864b06cd258e012805b12c63bbc1b349639dde192e012805b2f5209c4325471187ce3c92325d38915cd18262f585df89ee1464032452580524f6c9dd44efaba6178ca0b94068073089c2ef93d3006a00e40e144dd83ea43148f0430f891229aa16ed10d0646550a155c1f9065247aa14fd24925de5d4c1554261aa82192c30441c7a0364054262901282bb4924b6b401382ba09d4141827f060e321417d82ef0026071c187831104c20a7c16e95570a4a13ba14fc26104fe09d417d82ef00260c441878c85038e00947d08e3509ba47b2130c27f04ea0bec177801306220c3c64281c7004a0c1c0ae828304c213bc14f84dd15c22dd452e833d1c6638bc1ac8ce289bb09fc1418307190a0bec1778013061e4b2c0fb939509ca585a14fc311061e0c2c7cc8fbf1f821a042d484dd09860a7c35392cb12025d140778b591f71137601280851b1a04acbdd89631e7a3864610429f9f823efc2d48f990d02130c353890101de2d647dc974509ba0a7a277c2dd1bf1098613f827505f60bbc0098311061e32140e3830702ba0a0c13086cd272a585c27781db29ae57bc50244ef8e5213944fa42618e5209fc13a82fb05de004c188830f190a071c012815d15d20f3c130955716ea32ec52e8e4084c3057417d82ef00260f3c13f8275190a071c0128307050602141308c2126b6076a1e7ce1915a6476a1afd4a717090c468778fd511290c3e04994271c75071e1e783cd0b2e07b4949401384fe458c17782fb190a0094183815d04ea0a0c13f81c700260b740ed8047242a1f3caab8df90a4a0c3c734824f23820134573430f861e0c44732904b049e1854a9643118e62437481e430f821e15342778fe5008e5a3c38891c12a5a2bf415f87970afe18ac0508bff18222ddc1d7830f06221c3c8bf835f136d1c461278e5e8a4b3054277900280270a0c183827f04ea057464282fb05de071c00992cb09ca1c42009c02500262c947d08e351f663dbc7d88f971472130c09580fd28a647b2009c025010a14940b2926706da004c65a904112264814610452593ea13bc29297451eee32544f784e51639325664a87331f6927d64fa84c30e2127d60128e4313ea3ae48f68fbe853f009404b85212c2e15ac2618b7514ba390a0e3c2fb190a0c1c0ae828304fe071ca138129224e0fa414f8ca9182a2c742ad86091f7532a65928fa2879f0f3c6ee82ef0efe576a64acfdb098a3f3c2778fde990b01640928166984338dc7d08fbd1f8209543718c65185e2a04826879f24fa332c5fd921518911f3e0b280b11235057617d87cf00b2057496a811325c2059a3e7c7cf05f600941f3942702251f3e01282fb04ea0a0c04b93d300e21f3c90b925b2dde23963d786728f9f43740894059a1ba0b0a001c8df11ca207c3e782630006016260acca92016401439890088c37186c78a41b3a14253d4a8781b297cb02a40764bd38f5e483a596c20d072247144c34b27a78e4d7a58dd077210a13247914215842a3c8a4f3c9e7067a0d0c67049e7965a))) (q (ReplayFast.packedGroup 6 0x407a214c0770a5e22742149031089600a42d783f68bbb03141158021000e03d415882f5241a046418587e721a21eec7a5925f0bb9164e26985f30b52164a408c4d30be616a42c983e70b52134c2f9825911da001c34080c50456008407a822505ea3b3481d88f120660f6c03786c31e96003c40885af1a4a40c2478c2f520760b0c1158007044a0ac409f82fd05f63ed412986510b6a464c81848ed856204fc17a82fd05f60f9c1618ecd0b26005447490330b6b16d44128c93014923a617a83e70562005481d80070d020314115802101ea08941ed806f0d863d2c6af9249001e40dc27988a9099212a2412c07708b6025c3b584288d870f6c037932c8b6b116c89c459387ce001c340822b044a0bd47da87030bd247342d585b91e9640c41ec944110ad134e2d480c50456008400384b511221cc426982f50b2609d42708ed08b2713847bf44d385ea12ca25ac2f509860fa4259cecd04ea3df2115c2b105ea0f9c1158e5e87a701e42f580a4845712cc1f380c5000e0ac417e82fb045639e41f387330d0203d47188a3906b20b3426596e922f6381c7368e730a5e38440c98e1a845712cc1f380c505620bd417282fd05f60f4c73c85a9096a08ac6d48e72896b09d459d43d387ce0ac417e8e7909660f9c158813f018a09d4708944507a639c2259c3e7056204fc73b43d3928e52621a8c3591c0d08ae00382b1018a39cc2658a3904ea38c2011c02303362242003c2b105ca001c1f38e46800f001c172859307ce08ac20897871fd108ae1f382e505fa20940628fed0456132c6aa422b85ca001c1f3835104565e1c38185eb239a19247cd8fe907ce134c17289491e8609d427c8f7886a30f9c17a82e51fc908ae17283e71fda3e6c17282fd104a134c3998593009a013c17a813f000e1b0c17e82f5027e0f4c1a885b70b7616d42cc859705ca0bec5848c55069a5ddc61882b317fa12d49a1822b27120994bc6858109661c9a1a8c5e91d9e0d445844857805216cc122946e8b27134c00382e507ce1c0c2f591cd1e86252413a8f792242215c7cd44d385ca04fc1f38ff4800f001c2c088ec800f0b9417a800707ce3f92003c2e505fa209409f80070e6a1ccc7ff400791da0b94062813f05620bf441284d307ce391c1f38ff507ce23c4265843712923fac13a8f9b1ef219442f997ab1b92239c4748593103e204c3dd800727ce3d0c2098d6c91e30f9c7f844d39ffa400472485a90042525c7fc84d31fe523b617e82e505ea031415888ed027e209447883e71fe210f47f648f1a0023f9c7258fff0b4e0084a4b8ffb09a63fd2476c2e5027e23b42708ff491db0b942708fed1fe610cc7f589490c9e0b9417a84e11fca0ac472382fd104a031413a8f790be65eac47388ed0f6e23c48878fef1c3a451403b844b113a511c7f44e1d8a5e10cc7f54e1ba28a01dc4da80969c1313445a180171139381ea1094ec9c07094c61d4def86b201bc293484180123ed2007c0f5044a210400794eb00520c2c86890309b53132c67d87311122110c7604d69a09242bc39990ac99ff41cc61f4cfd8d02483267dc0230042384265ac21103952f662d4903c975f341461a82b915690ee682c8f8107723b52594c2b922492a866448c31055e2ac20a3c2b9028d277676c819b206926ce102941e9053069c9c483be8f0705fc29e8cfb21890f860cd802301ea1a041ac9153023107c61669064827f04fc3c1816e827f0f9c141853f04ee04fc17a82e505fa0bec0f892591cdd0c3e17a916283e305f4056853f03e226cc8b180ad07c205f441487af056219e42f491cd153a0a944ee830f21d926ce3c389b30cc618e431d836d22c60ac44ee9537298527761ab8cbb1c6d07c6056853f2a164b3c90b81f10cc62ca415894c306ce38e20f8c0e30a7e0f840f8926d0f5e32aa0f8c0e32a160d5410689dd0f5e42ec5ec82b1007d04fe17a82e505fa0bec02083e7027e0a0c13b80ad02fa42840b78aa103e12ca64d986392a6d2a86594863915412ca6550953713652a861f088298f5e42ea0f8c9ed2a16485c02090a102de07c46bd8213039507c602090a102de4b3c07181f12a164c2495187af007e0c341a482370bd2530c1b38e12887f29d423f8c32827f0bd413b83e700820b9409f80ad02fa01e40b788290e065e1c2f490ed087e2a760c38cb4905301e402082f505ca25f4b63836d087f458c5ba804f14d504fe1f380ad00f205bc17a827705060f9c020860f05ca0cbc0be8829027e37045308abf153a10fc3878fa522c62a8a414c7ad19ae1f3c65d8e12827f0d5c1a685e5027e0decbcb8c3e8bcb5e4c530446fadb6441c7e1413f96522a72062c3e705f604fc791878305060ac423782fb05ea0b940b783e7222a09dc790897d06da17944148ef7018a3c42414ce091d423a74129901c818b17940628efc8bcb3c6c20a8e1a818b03147858e1d06b2094c60940c5818a2a741ac8f0888df0bec09f83e72f0e1c0c1588f230506386c2f591cd00f219ac779846f1e363bf484a824514e911be23785e508220f9c70d45e587ce3c5a237c3e71e35070e32494f6827f070c17d813f07ce3a7a0e1c3e705f6070c2208f1a83870bec22185811e3d04fe1f3813f05fa0bec3888da905ea0b940e182751e123bdc2f98a3909860d6434087330b52002c42988e712020dfcbd586a10776) (q (ReplayFast.packedGroup 6 0x4f3c832406f827e06cc832806f022d02960628003000e02fc0cc94ed01de240441d8833107e1fb409f908105860bf498d80850d020024115802101ea0ac417d80f302321a9c9da806703260df436d809721d202e405282531b760b120ccc009000e04fc1ac811784ea3e32079cdf71be60214340802101ea1f944808119022e03cca1b86a7276a06640a594ed0e5a1cbc36e827510763e34411825d04c618c414690e8817f001c001868100120314115802101ea089409f82fd07ce4c6c05f8ee1033642041dc83b307c204647c687e50f6e0e0482c83d9005216bca23941b11a6112c20f90f120c90e060628009033608ac010800701ea04643f387cb000633f4185813f070243448378f610186009c1268056876704fc05f80c5000e08ac004800307ce0bf417d914b16360f7482c81b3076644da1eecee122962c6c1ee84c9210237dc6f9819b004203d411283d9005214943e087b90f7a20fc43687eb076653aca769447022a41bc364813306b611440a6948087bb528c035894720c90ee609f80bf018a0ac4115800307ce420477090bf082a41bc1c083b38b02452a1c0c0c50012066c001822b0042001c07a8225027e0f8467e81191f1a0c2c3f593d121a241947b083db00d6009c3de40bf8012000c399813f05fa0f9c98d8007018a0bec05f8edf0336008c1c0843b23b23d747c5894720c502fe00480030e6604fc17e83e72636001c11580c505ea02fc1d98eaf14720d642f9800b0996381c4738edd2f56193c2c089dc87671ccc01080f50336511401183810986132c7c38f89076610ec7c143b38d02089429781b307720ecc2798b430972005c2ce842c876716bc1ec85252776019c43688d5085906ce2808e08817f00240018733027e0bf41f3931b0456001c15880c505ea0bec05f819b00460b0c1d9945103662f8a1d9c3e7027e02fc00480c503360b0c11582b105ea3d9c0d9c6510182094c06d804503662e0a1a6c8e72f55031e060808c817f0024001813f05fa0f9c98d80070d020314115822505f60cbc05f84cb15ea3b744a38ed707b617c406388d711d65eac3288eb4818f16bc2d88ed50b3e3aa205fc7330d02008407a82251122352c35383b3029624044828db11b5a03bc47594eb29da0d7405f8edb128e3b5c1ed85f12f56234c32686270b5a16c4a2540bf91421a0411283dd095612a428e94511dae17c4bd588d30c9a189c2d88954800704fc17e800307ce4212036c07915a656f4881842a80070f9c00182fd1fa1003e03c94f68007003c3819531001e1c0c1f38003001208ac09f82f505fa17ac8e68cf9133601b41228f6280db01b42c087652a4a41fa036c7af0ced003e00182b105fa003c1f3855100da02fc3289082817f04fc022406d801e0ac417e83e70aa225fc004813f05ea0bec03c806d0ca20b0c1e9834f0e0206cc6168b832e1e0df4a218c6680db0bf41f39082801f0f9c001822b027e0bf4007908304a61944022c0db14fd003e17e822b00f2420c12986511875000e11582fd01820f9c77183e7001208ac00382b105ea0b9417e827500061c0c007804d009e47342f585e922422a747c7835915ee2fac1a682b31821003e00187030b9209d411580bf018e002400382fd065e01146e285eb001e47341ad8f372242091465d8c3d068a0d343748c0115f6334c48c4045800609d4004800706b2003e38182b105ea0b942f591cd0bd2448454e8c73055e304a001c3e705fa420c13a83e7001203141158021000e03d411282b1027e0bd417e82fb00060114580897f05863e3c2da906707b637bc037931e800708ac129813f05fa0f9c98d82750012001c06282f505ca3e3c1ac8003001e32ecaa8905a801f1eb460940038be60d643288253017e031c064802107b200a49ef88df0006207c3db806d029637bc12f944707620a3c997400985ea0bf400483e7207d002621482f5018a0ac400483e7027e003c1728433088240d2219cbd9010a16046d4903888530bd4062800907ce04fc042819d20721604217400f87ce04fc17a903c80130f9c17a813f207a002400783e709a6064c0038681018a08ac17a85dd0e06480407794eb06160f9c01080f5044a3b34a98809727a6019c03b97891a023d343da400f801e0bd41f39034801f003c3298428801f08ac00780c908530f9c8aa400f85ea08ac2698009087a003cbc383e703263b34259903108663ed481984f900ee3d2c04b85bb0b0a24aa007c3e7207100261f385a9000e1a0406282f50012132c2649039096a40dc2f9858105ea40ec766822b000e089415896c7206a10a417a8a3680130bd406282b1000e08ac2698193001216a43408ecd207612cc00796c7206a193c3618077012e455403c8e028d870bd42f980c50456008400380f5044a40cc361880f1e95003e17a85f3058616a4158813f05fa0bec2da800f11d240ca007c5f305ea40ec2d480070d020314115802101ea0894478903307b601bc3618f4b0b3e4924007903709e656d2004c681001240ec81884b307b216bc9f285dd920224e42c9c581207100262d48021207640c481a800922a9134e2d480070d020314115802101ea089415882f509a617cc408859307ce3b3481d90352d8e193c42081190bba1f949e4903090830f9c2f985a90d02008407a82250996132481c9037085240cc3618f4b1082) (ReplayFast.packedGroup 6 0x8ae0889180844b1e8c227421584ee53ea0f8c00305f1070e09887a683670b6c9ca419987d238e20b2c06329e2116c0a68b550a12141c2c4897a829b116c4d2414b87ce03fa09fc27105c1048e031805b02da487a08dc5812e9d046614393e91ecd045e28c85170d7504565cd848b14d503fe08a933101fe00940b883e7022e0464121901682333d7c08bc24704a2000c1f38f46822b0ac407fc115022e094407f4117822e0454715824301fd045e08a824f01fd045608a80ff04aa09247a041159c42390412580ff800631e207bc003061103d631c935f1d8d03ce08981da81df17fc4da8d9327ee54ea071c26505bd035e31c8b2f281903569bb8bbe818b175c5ce40c38eb65eba05fc207244a4d62053cd230c2a347a052cacf0c2a2b2a046c2650f9d01be1808063000626ac08080ff021e029c06b80a901b207e40f781f50132016c03c8085079a047c091827502ca0fa4673923100de24bc8aa8b111ed2367480182010aba3cec0ad818929a22ffc3fe83ad02ee4c02037c1f9015207bc06c8ce7079a035c02d806f1f4638044898d930c0e165ca398df506ad01be031807901b202a406b81ef079a07e467381f5246201bc0558c7700f2023480c8f470ca634aa046c0791c4e020667496d280df3f1c63b8f851c9a3d648088e270516362a036d4c3197501ae371871080af2e44a5c405596b25a3ca11404980f20e9a011d3e122ed00362dd91948017266c31d92eb275100263cf9392800f03048bc400387ce000c11580c5000e0024024805506f653b441c88830016003409f82fb042a008c13a80792f0e1c0c7e78f8d1c32416442b8f6080ab002c006813f00aa0f9c037405580aa04fc00583e70012000c02487350b0241f202ac22b0052002400180490e5e1cb4005800d018a008400382b1027e020402a814d0296019c1f3906f01921c0c0358f610ade035418985b300ae1f243db881301de521411694ed06b61e9a035d1cd0019019e1f38fce80ab02040058003001203141158021000e03d409f81150fca1f9c07787cb29da01541ac80671fae3dd406182751d7d019e005822b027e03040648f9304ea3bb2024c3e70092002c0068003001203141158021000e03d411282b1027e3f3c04680a500da09d403385e710323b8483285b90ade0304035811b20b1029609f800b1f9e0234161800d0006002400380c505ea0b9417d8193042a008c13a81991f1a0244a7682cd1076419442a86f30856335c1bf921518ed0236024800b000600241158007027e031417d8079004601b413a8ee101822afc03e8a608093002c0068003001203141158021000e03d4112813f05f60f9ca7b8079004601b413a80671dc241941ed806b1f9e030404687d30fae1ed43f58049022902061f3800b001a08ac09f906f082201bebc3905880db0d447c6406787ce0b0c00682f505ca514404090f1287e375c2dd871d28b9008e0c9821504ea025c7c6807703e1002e00681c30006002400380230be6002c1a6402387ce0314003822b000616a40048733004203cc00685c90d0203d419780232f0e01b40cd94450876381c1d6835d00de00a40338149022a1f943f487ed0f6e03bc42a88eb121253ac1c186190d421e742c885ef0d8250c42be857f07f501be82a904f128e414a033c0c50006001c006870305ea019c07794eb0616458c1aa4067845600a41ec80c5000600243998007001a1c0c01080f5044a0b94429838307760d5418594a1107e1f04033930724d901b606280070012000c1158275004203cc76e800d04ea04fc17a82e52f0e160489b9097287d008e16180c5000e08ac0108009000603cc39985a9027e0bd417e8f8900da3abca22843b00463e1c7c184c30a5e01bc2bc85830c7a07dc3a1406f801a1c0c17a82e505f6038ca858783289e32d4936835480db0314003822b0042002400180f31f121ccc00680f5044a5e1c3818f8100da01f404a81b31ee210440648abe80db3e0401483d91ee200842c08f85082203240368057048a473479a406d8f921f343da88eb00ce5eac04b806d21bd003600380030d020024062822b004202fc03785a90e660f9c07980a5001a045c353890104ea22847c481191b9217b486f912900ee538c28e80f71f0d04663288f70801b1ccc2d4868106b217cca76800b1076239c48088230c321a8429385cb001a260208bc0c5023204440c9811707ce08ac001800900de1ccc05282c3017e04fc17a82fd1ee21944129825d012e01cc038944f160a127c584425d80f2016c5824119822e031400183e70456001c004806f0e66029401080f3027e0bd417e81191f1209747b8865104a62e0c24f8b8684bb045c1f3822b00de029405f813f012a3dc43288253008a03240d9c5811f0904663998350822f09d405f40f38e6616a4265819f112102961f38009000601bc05f8007018a02947e694ed107623ac42a88230e6616a413a837f1f1617cc30c82b504bd02961f380bf0012001c1ac82751f1501be1f3813f05fa4c6c05f800700061a0411280c505f642040cc94ed107e20f4052914b163601bc07980770366538c82c85ed0b5e0f642ca40f3818a08ac010800701ea089409f906507b61f0401380291ec2167c82c406f85f60bf409f8b1b000603148a58007033253b441f88730456003403790590b5e511c4c085ed083e)))) (q (q (ReplayFast.packedGroup 6 0x824012964916fa16444da955b1882021436e8c550c2a1584937926b189e08bc60b46dd80b60094054964907d2164489d89b5074a275c13b90f10ad716042b5459196fa0eec9d283770c22305a10ac62b090249ca0eac7972705029e0ea86dd17be31fc423849303aa1b745ef8c7f1a0a02a43238bb51a22144468d86e907da4f1c3d580790b02085469180a70ac216448484215842a275a374c05b166a04c405486bd0f0a1e2ca88927721ca22cc66d825904ee213495794731a45075602d8b350dd207545f9834300f232642e9879b00b600948ad8c9d07aa458c4da8345070a32446378c750afe18aca8246e98db601e468f8d050ba2016c59a8d05184e014403c85eb16ba13dc0018e588dbb34840ea8c9a8da7511c01494928d87162c27946ab9e0a1aac78184c50e211aae78284c709963f72353c1f5196635c4a54406380c62b821e9c06307a51a8e03186a280bb018c02e461b80c6186a277c06309dd059e03181668d43018c3a6457580c615d2347c06323c91a360318b888d03018c7e943a180c60e82278c06309e1194e03195b68a0b018c282464d80c6489a1b2c06306c918c60318f728c4f018c8f7460780c62d32186c063061917c60318e608bdf018ca62423d80c608f22f6c06312cd1776031957c8b97018ca6045c780c62eda2dec06319c116d603194948b67018ca9f45ad80c62d422cfc063141d166e0318eb28b2b018ca7e446b80c611aa0e2c0630389164603193448adf018c926455180c642da1e5c0630795037603180dc8383018c0e0452f80c63ab2293c0631e5d149603192948a13018c3a9450780c61b4a27cc06316c913ce031850889a7018c3a244c980c642a225ac0631e5512ce03192308957018c7a744a980c64222250c0631991127e0318a2488a3018c2de444f80c61282220c0630b3510f6031912a8867018c885442980c6448a20fc063289d105603196ba8823018cb3443e180c6588a1eec0632f090f6e031975e87b3018c77243cd80c6487a1dcc06329bd0ece031868e820b018c08243a780c6475a1c1c06323350e06031899286ff018c875435d80c61e420ffc06303fd0d66031918e86a30e8c3b542e985d25a24859855b2c6106ee03187a30e32537a0d7c063035e4dcc0dd8a248627060c36743119af2360468f897317a90c2e67c86ba85f7018caf1868c85f318ac9168459112623cc45a95710cb908ae103929e8313082468e410384160afc31580a10b8e2592037cb01190e0052036c00326f2021413f828304ea024404a84f703120c4417c830b00de040c1f38515000626d40368d252aa24d4c17d406d800608ac5028581246e01b2115c05b00f20c1c356835b16223da46ce822b1975040e001808500f22f34a5f881906b639ac17d406f80c60be40c4828304fe016c03c8003213e2064081806f09ca0874467430ba8ca4d0438d947285f30c440c484f7012a024413a828304fe0214001937900b601e4a7d8351164a0be438f946506b63da42b0831306160ef41ac952d10b62fb21acc24f048638a2189c0791ed2158402d8b1128ca13dc868918d2e4208ec2cb91292a020c4c78983bd06b2093c1288e9486b354b45f68afd144e30aa189c00305de0c1c820836c85f313dc042805b00f2000c189830706b20be491b881914090be65928f69231a0be42b08d69291a276c8254359a9f20bea189c05b164a01e41ac80f70d6e1ab458e835b0ab60c4c588435980060bc49e2835907ce345a1acc3e92a690d4600186cd13123cf44b589cd272a08c41778b111ed20c4c1ac85610a2a15746c043139e262dd45cd824f0626185474b431183120244001807906221b344e6939505e220643d5870486230c440c4828304fe000c9bc805b164a0d441ae82610d6e0fa458e855b1f950d7627b805b163213842c096da86a3016c001937904fe0a0c0c48311164a0d4437c826086a301e427085e70b7213dc02d8b190b023f0a188c18901220a0ca3994fb07ce359c17a418980064de418882750006024402d937912262624ad5835b00f22ba41a882750006024402d937912262624ad5835b00f22ba404a835903110d6e4d1923686b33da42b08312862313dc02d891300f226d41f3921d0bd62bb20c4c0030122016c9bc8913131256ac03c8ae9012a09d413f808506b24e54188878b246e06221accae912260b3c1688fab03132c447b48313040218543cb926b13ce06221a8c091012a01e400193791ed20a0c13f83510ae2000c03c805b16223674088835903ee27341a6881686b3018c03c83070d5616047964351850609fc00192cb25b652921a6c5c3134d0c4e73f9332861701e402d8b110402009479d952d29a218543cb81ad18550bee03c8f6900b62c942b08b110402009417c8f3b2a5a4d440c442f9964a0dec58a8b748207009413f896904ea0a0c03e87a1213e51cca7d86b5141a26843c287870e2e263438d83e70a9a0c2489482a50b720be404889cd1c4e040a17cc1db05eb1604700410380c61e1c58c8cf5031a54b42439419020654048fb81ab1c020ef481a42e585ca368c70b42e5849e090c70a42df9776328c61142db80c643d207dc06301f50b3673d8dd285871ac42d1428d80c60834774428b802e2eaa131c38b1235097e1f3824b80062d3a123c63b13dd091610c881a845b1ebc33991cd0549) (q (ReplayFast.packedGroup 6 0x4b342ad80ea836f125c80741ab8212125c4148fa2826f145c1f4810d030205fc00e80ad030607cc07880b7024a1624019807d007e0914186410d81e202b42c080b7024a083402d84990b1201f425a841f1bb607fc089813721160902078c125015a16041d1905e81bb10542da8465093218ec07840b7824a0d42056c12506a202dc0b8851707d2058405681250a3201f4106805b01ba0f846ca810d283a09d41d1842d0a92018482f83df0062058e15181da821b02dc0b8805b01ba08346ca851707d202b4019851900fa09c42a483cd04ea5ea47168d7b05d1037606e8517016e0fa40568033024a144c28c820d00b609c425d83a3021a072c1968d7b08690436abb80b702e2145c1f480ad0066049428c807d041a0e8c0e58d7b10422c7c21a862705be148c1de962481bb02b472840b780060ed2056c20d0a2e03745e987af0cf2049431b80b707d2000c05640f1ad7a561c25d40dd816e39ec3d794d9263200cc09285130a32145c03e820d00b61724270830b2f2a33e425c80f1021a03741df928d19b9043667c97950f5e536403e836701bb446406e91cd04fa2662078cfc32c4a30d46a38ab51a82341435f820b173902de09285190a2e083402d80b707d2536498c807d174a1524bca8cf9085a208406ec68d26d61c9a05bc1710a2e0fa40b08e7b263215343d794d90066144c02d8bd312fa19e4bb8844d174a4d3405b814b230a03741fa95ed2e8e2cdc1de81aa815b54240894033841a144c01980ad00fa15a42c1813501e202bc28b849f038a17b4092801d05aa0432078c20d0a2600cc056858300fa15a424f81c5024a2cb48c24033815a144c2b4807d0b0614640c181c5006603c45e8863081e304940f9820d015a160c289807d0ad2060c0e2803302e613842c09249026a03c430281b7037207d4bda8b68826b0fc420283db030645ba056c513041a058c05681f508c60fc2056c51302c605342c481250a2e01f410680ad03fe13cc24f813508c215bc2a2908b038902b60b185890a2601f40c18185015a10148b783da815b04940f9820d02c61624289807d030606140e2803302e6145c0a6851909220ecc2ce941d0a2e0fa4056820d024a248c171825a8767058c2c4851300fa060c0c281c50802118424881f30a2e0fa40a685190b46188c27c83b31246096e09281c101ed058e12d83e702c5096e0928513041a141401993cb25fa165c26e825a82c704941068163080e45cc1ec440782c608342c68781024a146428b807d080e127c01b81b50a8e11cc862859d283a11a22a3c517080e00dc289820d093e06d40b181250a3201f42028599260611a617180f6880f144c203840b0b2e137428c851700fa144c2059303080e058c10693192672016c0ff80b508d20ba2282c20d0b1a1df409285130a2e05cc6f491bf026e548ca6594cd0b2e16648f085050a8e44a21ecc9350c0e10c2174c2e907bd09061ec916f04811546105974c8a9306dc1e64543874647121f8c49f080d0c3e1d180f6810f36740d38289010d031606282792be60efa13cc279161e0c3c1f88c7f067a2fca1f8c713061d0be609882f8861f09e458780a7151603141878c7f191601342448511192e1de43fb87df11f240bc5c7807d193a4b3c64c90c117e50c3e0538a8b04f22c3c10380c5061e0f0443087f507e10c3e18788610fea029c5458279161e03141f8cc8b0ef2144464b430f86ea0eec0538a8b04f22c3c10380c523160f2464c8799193a0c3c38d8621212509e628c80c484c7549c0a54257942a5dd211fc3a5285e284c5d640c59e92326c64580a7151608fc6488483018a2c3c13c8c7e818b57ac0538a8b1936322c2898c970d7e31fc5f9820b018908fe6458c9b047e326431c849104ae098cbbc83f1165632721f8c30f18fe1e7419780a715160df45c78489077e2fcc34a804f161e5dd40b1809923090c3e63f8c752d1a0de403e8c9c84c7095c131830f18fd098e12b832f1916326c0538a8b0776082c3ce965910c224442448263161e09e61df869484c70cbc2898c970d7e1bac2eb8bf284af326c645823f193212441ea8c7f014e2a2c24483bf117e2fca11fcc8b014e2a2c11f8c7f17e6013c15e86490bd6326c2e883d50562390211fc0a71516322c2468c9b115e0cfc5f941a98b92052a053c0871916021c05383bb00f236742c8805b161e32640d48c9b0ba6121c34e41a9810e029c1dd80791b3a164402d8b0f067a32648c588610fea0824645805104ae05640c48227025a36946374087810e03ee4eb805b004a0fc2043c0a70b220eec043805b004a02a410e964906ea2e9c48d927504ca598416b8faa810f016c012913b08f202a4b2480790352439407d8625177e2f5457582bb010d06a689d955b07d226d413b90f104f215aa07dc07900b60eec05480252c92087489d82632ab6024404290e52aa20a8c3c386430c7e53c411f80fb0a9a06a44c4823113be07fa0d4c2050776016c03c8b1d16c605d40d487ff10be596c47d8d8081f7016c012913b01525924aad80fb07d201e42a4854304624f142a88ab704fe03da2a8cb1d065a17ac65b83552a2d08fe05490e50c860a8c02d80252aa2556c048821d2c92154411f899f1e7a04144d74263804a0994131838b19a20b3c6be8579163a5234a7b90048b23029c02d807917e6314457f80a90f3e) (ReplayFast.packedGroup 6 0x46c02f8dab00b221bc44080c700c61edc46f88750f8e01cc6fb8dcb2c9e37c41d0807502fa375c8b28cba82fb003c0e580c729e2110408d805f1b5601643db88df10ea1f1c437888100e637dcb278df102fa16ec33785e282fb003c0e580c729e2110408d805f1b56016443a87d109aa1a241ae85bd1752140c08086d91b6e0c7c6ea824f27dd01ce08d800f0d12031c6e5827d1b86215c2ed8dbf1bc64f542ff86a50a7605f45d4405f8396031c06f805d001e135434480970b16007402f91b32b4a0e0a038c07d07410176038807300b904ae4fd814a80030f9c000812b1b6d00060dc895f018e15fc25388a911461fbc43681c51b7e096c0008df101be511c6d54001838a36fc2bf857d04b637c410685af029200041fd425ba9c2003a106c1c51b7e15fc6f89447237a36aa0dcc95f098604ac0dc84c7036906ae13a8dc28257257c06397c30256228c43681c51b7e08340d58daa841b003c2bf857d00524eec1fd8df10b56299a0dcc3e91b6d06ae06f93d88303060400741a7866617620c0c6f90cd617aa0bec74b0cda188a063c00f276e003c0638df1035637b44af97ad02fa110c6fb866b034d05f6bd681ab051a37b2063c1ab1bda257cbd6817d030237dc0dc87d7106a21c421c8de31b960a0413b8dd91b8608340d08069018e36ac0018dd504b602e4bd48dbf038a01ec6ef425b877a003c16294110c9236fc81193c2818f007c063420d84a2000c6ea41b99bda229400784eb09aa36dc12d8dea8303183c106417daf5a06ac6f681b9035637b44af81812f5a05f46d584131bbe01ec146417d801e2b446ef82c90c4e372c0be8dd504a20b8caba8dbe85c715fc2be802b04ee370a164c95f00f206ac6f697ad0872378c078849128a9096e26384a6841b5eb40d581b91bd9073622086ba833b15a40c28213039906060bd811b1b6e072cbd6800f0afe15ec2be825b041a37b40ce8bbd1786124c24884390886378c6fb842327861d2c38c818084b7072c2c0825b023637b40e5817b2f5a15fc2bd8213039a061469c845b051b10e46f1425b823637b40e5817b2f5a15fc2bd807d042607340fa81851a721244abd81b9888637da0d3c5ff278636143a0874b0772363c352942b08ba12aa0c0c49900fa11742838bc082f70c1c007412b8d0603e4256411ba76e003e1f3800e80b315fc2be817a801f06e46fd820d001e01646d88ded0996004c6db4059801e08340dc811b1bf615ec6d88df71bda1cc421b8de300ee0164464812a80b306e46d88dfb023637dc1068ded086e378c03b8731001e15ec02c812b8ac6064c04b4059837236c400788cb1212004c6fd88a1094a37ac3db81cb023637dc1068ded086e378c02c8db7025606046ef412b8afe15f4014812a80b3003c10681cb0372046c6fd857b1b6237dc6f68dab0e62016421b8de300ee4f8c2908ddf0326158c46487b701c30714bd48dbe80b336ac1068ded037236c40078dfb099613146db8deb27fe2b04017802d00b1003e0d3800f041a072c0dc811b008236c46fb8ded1b6e0364070828d04b637aa146cdfb0e6216a425288a107ad096e02d825a81c3003c0e581b91b6236dc06c80e10082016c26196490ca5096eb2496ec801f069c6fd8079041a046c6fb8ded0996372c007825b1be1003e0d3800f017201e440c8dbf28261f243db81c5220e377a007c1a700f2083408d8dfb1bee37b46ea84cb1b96096c0078df084b715f4328825318a209062878c58834f072c0dc8db101be36aa03ac07700ea069a106c58103970f9c4af41b98372046c4ad895f088613844ae41b987ce06e42c084431bd907162bf857d2a9106e608d83e71bed06de1dc85e8834f370c2ed8de2831737c42098daa82370f9c4af82811bf6046c0c582c9000637546ec81a7036b16046f641a78af61cd40d081a7119a158a0d3c7350342069a0c5c18b035716044af418b9bf60a0c2618ded12be13146f584cb1b6e04046d884391bc6062c14093c30e76087c3d2843c834f216414093f11bb1062e332866d0b790606280814c826f26ac323411b87ce372a03fc72524a101ee889845b00f601fc36140ff8226441a078c07b0d410376bca8cf90d7654ac2ba40b796960cf468740ad80b600949fe4033837e2d3a00ec51707d202b400e805b041a145c2898589016e03742c08033024a146403e80f101fe024c1a38f3302360424a0e83a3257210b482f90b50316282a08dc0ad00b6145c00e849101e20d1c6ca85190bd6069caac40ff823602b2078c0ad0b025d3caf080ad003a124402d820d0a2e144c2c480b701ba160401981250a3203c485a80ff02e204360ed8efd2afe436207fc3a3024a024c019801d0a32144c0568589016e03c485a89870b0208340e7905f13b211dc01f8641047503c68948597225245442d9401d80b603c40568499003a18ec10685170a32144c09285810b1202dc87290fb01fe068c09c828c81ff12641f4863b1e92298c06e80ff239a480a07fc49900fa19ac27c8109092e32ac13e9742803b049405685811bce145c1f4810d030205fc02d801d026e00c40b880ad093203fc1a58dae81ff145c1f4810d030205fc02d801d026e00c40b880ad09324b3c0da8581016e04941068a630506145c1f4805b041a144c0568589016e03742c081250a3201f40d584a104ea06dc07f82f1201e))) (q (ReplayFast.packedGroup 6 0x75630a81d489bb082c1038b3889b3530c2c089ca89a724d49e18430898f493c4f844bfa6a6244a02ac055010e37e425f84c516ee2e0c15f8a58898b157c4db44bf94e2304415f8c1c895b146c254c7ab2131129e2cb823323b51296489951686db182c89b426d84da0db2250c63b0c6e18e4a4f9628890b01e4a96934715fa11e44898b19090a1444a68972b17d9121658c934715fa11e4489832f0b0214443d58485164a1e5c30a865d11fa225c6038c02890b0edc1d290410ec104f609e839485f70bec25f4105ab0e0412239c581201d11a63cc8a6513ed119623c807901da02ac04042938a1e31720bec29302f9118652b8051157d11360de8cba80674374019443d87ce3f1a017c4e5005d10e637c81bb0bd5107e261962d237625d2203c5bf0bf50ece3a083b28803196c8ac902e818715c4061805b080e3d1430f85cb0a35030e2708401083e030c5738fa2886b52a40ff441f8eb61d543a391c2880f1d443a383b90bd25cfc16d44018ea21d1c20081b70b021384ba387470ea2114498794ef0c3e4f2c2839523279a367c2708283163d10067a2973f0e8e0b6a16cd3b7195d08c6118898a83c707d44ac81e305b106f6012805b04ee09c471641b1836206f40ff43fb84b21ec21fcc4f71cb10fd68ac822a86630b6c0db43278f3a1e646c843178912121c56d42e5891232ea152c7af062d04f6b22813d29690a2e14294f48193177c06480031341032628c85e70b7257bca5f83e7019257cc17281db26860a2c152827704ea4ba2172c0030a7e440c03682832aa503261f38003019214fc0368fa28193179c2dc83e7297e27440018fc7064e0324af98fa3050600947e180031632273403b8dfe819300942f385b91f862f347d180c906622d1c52483d5090a2c6459f92290729032670b80c905ca29d2198c14f1c710c9e0128fc30006043c009830105de25a41938b191c1a292455d8aa307f22a5a0cac195152a0cc21f0c4bd01ed006e00d8b5308fe294a16cc2d901ed0f7e0128baf00c504860fa812087b32c2430a8b0481a7027c069921925a10cc65408aaf06622a621ebc65101f90ece3a5835c87430f5465d438387ce3c321b3c17b26790c66114891d0eee0c621a6c70312d107b60fa8540807b171401e84a880170cbc00581ed25ca0cbc00581ed0f52187485589d1050601f468c8ef507461ab42c0914f265507b6012832f134207b41a58025065e14b41b38283065e136ca93800b00fa0e8c4e4834d046e48741f39663298619b49848f5086cf002c33a8367074227d41c143a186ce0e0c005951f06ce0cbc1a581ed09b6024c1a6860c86cf0cbc1a581ed09b6002c13b82d18f5e27820f6c32f069601f41d182310c76262ca4389d921ca04f408f82d10397072c82b400b87ce0cbc00583a880e344fc58483411861002e0f68025065e0f9c08985bb00fa0d9c00583b304620e84133807087431ea4bd186cd0b7643941558323074249c21d9c6cd07660032005c367065e00941f3811313360b4c00541ed804a0cbc1f3811300fa07b41b38ac327da0ece36687a90b765e8c191871d24e20d941d0c04907070e8c14343678f520d9c197802507ce044c2dd823b2752353c13483a30b2a168a1b3c025065e0f9c08991cd004a0cbc1f381130b761ea4094811f133a0d9c11d93a92f1219ec6a797910bba509c13489d1238e1c7413b83cb12450d9e012832f07ce044c366811f290e0bbc006434b865e3654489431f826255ca176c131040e0134176430d87d2044a185c9d305b50bb6241866085d30e6c56a42e381121542164c4c90ca50b160128e40805f05a4016802f0bb90a762e88a74851b01e4af7423d80224fea015c065174a00aa024c07900060a0c972866707ce1f544f989eb0a2a1ea416d86f90b16160428c851105da1c7402485b5051a4f4ca0c89ad04790a361d194272572042413a9463077e098462a8b5f1a460cf47d1425b85064b92106c38b05ae03da0f4c2311e79072e26c80f681933c04064933483771be49db81bb0562145c1d441bb85624edc03c86f914ce0ea45d28271061618dc2db81bb02da445c00e81c583220f320dcd40105724a020dacb671b4d0006000913083570004395418b80024eb205dc00101750606000932682fb00040f4417b80021f1208dc001101503860008930818f000446e407580022362039cee7272901c614e84a880c7478c0cc405faafe3bf202cc63b25d65c84089400f89aa37f2000c0590002238c007400180020f9c6ef405980be5cdc063800f06060f9c6ec895f00b216046f6819f1baa372c13a82831b8637dc2f985a50ca21cdc30c88ef27e1017e17e800e80b305ec1f38db68057007404b40018002046c6f181cb0056060403a8df68057072c063805900e6037c000811b1bc60384437888100bd00060008059039600ac031860f00e201ce08d818a80e3031c00784d50df20e84038807909a62b4c4a0912880e3003c26a83a10d12031c03883a52832250425f406380b2072c08d8df71b5606042098df08057031c0e58001001e135406f852100e2046c2bf857d0256372c0318dbf005606aa031d11b018d000608d80011bd501660008059023637aa02fc0c70bb606aa02cc11b0396017c6d5805910ea1f1c437888100e637dc0318de300eb10dc0da4063818e212400784d50396) (q (ReplayFast.packedGroup 6 0xdc20e9c7550e96079c4a18064837b06f40ed410d83a6113c01289fb0a2e043408b41d3804a27ec28b810d0c4d05f610d8b7c821b1ad427b807d174a025c92c806502c205b40b4827107ce1ac43ab91b70c3e188410b87410e961d544cb817d0932144c9a1919f021905f62288ad72976141c6de846b0861054e4d084910c7201e4b5940dda796492408940d39e92034c6328c2f01ba0ad45fd8db50aea03ec2a240dd81ba30bc0698c650f3e054c03e8b85040a05f41e38865100a08540e98c530a9a159c5118c611502333c02d8111160d074e0be815300fa2e14116821518a615741f4903882fb054c03e8b850f4a08b46178377183e1c6c0be87610d720fa44a98c5282fb054c03e8b85185e0ddc60f820501ba15342b8856718a631840bc817d1502074c18a8b0703fa12bc08783eb0fba1f6c45688870892183c46185130d32316c24e84cc87d74adc06880cf17f602840208265189209142c08dce83fb03740a9807d170a30bc1bb8c1f0a9a15c4629856718c205e40be81d3062a2c1c54080d318ca1ff4401888f0fbe222434992b7088e31245fd841b04ca144c0fe4315862a474c97f417d98a6054c03e8b85185e0ddc60f820501a631943cf805b01f616445838bfb00120444316885d02fa015c8a081e50531054e61e80d318ca30bc6348545003a2c1c0a9857a845b034c06e8c2f18ca0dd41168c53074a31a42a2801d160e082430a855b07274aacb82422d86ea08b410acc2f01a6319403e8b85247a21943f08517160e30f406e8315042a27a218aca81250e40ba10acc2f01a6319403e8b85247a219444b88050a2e5a8c06e84930a1e312462d862b245a0fb410a81e108aa10dc915422d86ea30f406e8c2f01a631943cf8c690a8a00745838209078e218c47c822d0c2a5c1432d862b0a8231242498a80845b0dd406985450ae6084c634858d0a1e1df462d801d160e04c461780d318ca1e7c10483c710be241c43088b501ba1854503970518c21ddcb0f90d481bb034c6328479187a12342408a811c1e3122069c079150203741168079150206e421e8c2f01a62e1403e8c69045a2fec03c8a8103720c547028375013e00745838491250e3124a698633065e244c0e4840c862b01e4540809f00fa31a43cc801d160e082c1e388650fc20c5423c822b18790c5603c8a81041601f46348799078e21943f087af04264d9c9568c610a9a4aa430783a301ba4adc04284e1085d08b60698b8500fa31a400e8b07185e01e4540820b0ac6002c01288fb10c21fd461e92870ef2316c28783e90746397a069c079150230bc0c980d318d20c5431d839307d608b42a48b06845b145c11643eba4ea43941fd8c1e8727158403c819303a61e644b996c50a8d0c560698c6900f2064c0e98c2f06fa1e645408bfb24fa03762448c3c81a7064c61780791502074c18a80dd18920284069856708ae3182069cc2f01ba312403c8a81062a064c0e986210f5e034c9018bfb256e1f6444792d3192a3182069cc3d185e037462480d30a2e314c289855d18b607741f689fe81a75e5403c8a81185e037462483150c422c1c032928701a6199c1f383932f1a24b21c9c1b91c71034e3108c2f00f22a0410592f31d123a345fd81b9086e034a06ec07915020c540c981d30c421ebc24882a525e617245fd92b70fba1f6c43c87ff01ba250c25b8b0707d630f4943841681bb15342b892bf183e0e4c06e851e862b188403c8a8108fe271c624417d81ce49dc5fd8861108a21942c8915b185e0eac02d8b07072609648c491cf12c205d41638c0d062a04bc0be4591a2b6016c19789130aff586c2bec9610daa1b44509423f8daa08fa2bdc0ad150115d66328c2f1b6a0ad402d8bfb004a423a2b1c3751c0a0b5604692b505aa02c4abc89ce845b15d45c28563187a01e454080b51892120c04c81d308ae318403c8a810c7608bc60f87b104b208b22b1c575170a30f403c8a81016a312424181f518a6183c31083e9254e31a40e985632aba39ec4468889185e201c493879906fa28ac39e8c1f0e0e5c722bac079016a314c03e8c6907d2156c00e8563987a2a046248483160e00949438e730b0239ba2a4c54500f22a040dc863b18d230bc5c2837d040a1e6461e9287091202242b185490b92307c472822f0c1e06b4630456380f24a1c61e8149004a18ec540837d0912152460f838b04ca023493a8e6722420b3cbc54549811228ac38787fd1006212c3ef929d271d15166348b850a92016c2a28b068a9331946179299150115162a28b848a8f307c1178c608a8b30bc63485451502319461e837d043a121c30a927917f6151c2498be48a8f15145408c3d18ca121c1be861524f22fec05485610f3208240a48c4924de3184012953b010a49ac1178c1e8a8b4a6463245418ba23d24651852d00fa33fc0a9c07d0f3e02e46da8065091a01349b08c0d0a760cbc2a083a302a6225427c822717f618b4206415380fa081c60f8e0510a2398c43088650b021fd43f08153019e043c0428de68a83123410381e5026208ac62d87df2b06218c702923a8a77123402694d303ca02fa296cb05160e174457d4523adfe1aa21facb0514fe013461d4279891a4fe413c809f07ea4d52282cbe1131e2f5a280d2bd06fa4be44ab44f983060b3c49944f3891a22ba275c07925ae0fa2272c3ed2119) (ReplayFast.packedGroup 6 0x30e2090c54d001220c4287851501a61e5400e8121147e29cc53b8a7b041255a41f688bb09fa219c39a83c48243002400e855502422c0c108c12906a104862a688310a1e14540698795040e01340908c251886253c39a954c82430134b3884790a1e1454069879504260284ac58c571852061434a82b317ea537460c837925225c6c0968085024207fa0cbc19f00121534541801d0a2a2c240698197186201c41088c670a1e20c461f8c5d2b16312a108c51501a6007458489c1187d065e28a80d3003a2c24541850f187e31741ea832f0ef2562c3fc8c4b122e20c40cb420184220614490836d039d067e0568008828f1afc10483411572544c068c10f06ea1daa004c009028e034403c805b1e92067c2aa8561170210bc5c18adf16ee2de428a8209090e2ecc069869d0d7e0d047b49513045e2dd20cfc009028e03447a4805b00f22e1c6338b0918621e7c10082930a2a034c35f807119fe544c0cf960281a3051c004828b170e15540688b808517051c00485610aae0344631414780124a9c5be856118a903462a680d114b210bc0a393390a2e2de428a8adf009a1c4c224414796ee145c56f8515085e296428780d306822de494494692b1611242188146832f25c463340d19e9200242b0851715060a4c0688b0918622a0c28a80d3129e013461f40d184060dd45ba819729b611b45108bfd058e303c592880080130ba42ab855d0a9a0344004828b1842313a145c7a52e7213dc7a4849305ee0a2c24a8c3885171454069850f00b60a2c3cd85d105b22c0c6228c2b18ae0d0437642d98f4a1252145c0790bd6016c3d28c5f15d21c6416c83db2a2d002627b80790012317c62880ef0515002630787a52e7211e47a4849300b601e400485150a22029c61a808718822bfc62680a305f1002613b860f0f4a5ce423c84f71e92124c02d807901a6002404380ef0a1e0cd42e8828b1606311462b86af2df90a2ea2b922f09aa0a2c41643359872308c69a84b106b5002602d8009184648744348c328013034c02d85d10cb623dc47f88b510ce0024613850f06690026069805b00121a74696859115ed0cd6a5e8af885ef1e94b9c84f70a2a1ae449d82f707a503467a4854d05d215742ab84470e32113c22a8a79186a309c0438c510112122423580d3065a270457f8513189a13cc35f8497066a533c60b817706ee34b45e7886510ba1dcc068884b114e0d82235cc2718a230d428c8aff009a1b9c58e91cb074a286c8ea445585d215342ae8557088e1ae4226444f992a111e6278c3914fa145c0448b03009a113c99c85150a1e30ac0698c5708aa253c2238c5e889f29f461c844f0922317c22a8f491855115628b8b0313821454069444f94fa30e428b8b03188a27f42878c56888f0dd41bb8c1b0c424b62174c44716fa153c5c082e90d6a1132174cb79088e2df42a78b810a9a0ba456f83e90a261e944a1805b0e3221ac227844d0d62531c0db814d184205bc352945b0bfe545c32091f506e1113e06a8c20889b0e9441642e9889a29641748c9517050ba606989c1073e2ddc1748b72889b034c03c8b171706551423c8f4916ee1a7407d8f68888f153428b8adf0a2a034c5bc844d00f227a42878447170655142498b7f0f361bb45bd444d96f2145c56f8a5925121134287933916fe11241978c088893081c069844924422e0c2488b7a889b034c5bc8a590a2e2b7c5bb834109e62e0c31083a529e511263cd8649040e01345d99104888f0cbc1a096f516ed10de001870488632c9c5bd442f8a1e2dfa20dd3f501ed105ea9c92448813137c3b8831e87f70cbc00581d9824a1022068c8b90fc213ec0f281d901a10fae2b0953d06fa4bea1d4c07904ba30b45c1960918cd0db604a801286b35e548e68cbf1b8e4872170c2e101ed0c9e259814a864b1c9c1ae431d871613e211fc23f26510c5e300836c862b18847cf410388fa040a091c12300490c262448cca84db1c8c13642e58f3e0c9a0d9c0170365031605380c4856b0f9c5b39038843f087c8514231a5ce4632116c3a90bd5085e255864c817b080c05e4215800608c20fec2b51389074e640877482e317c41ac4117862e4c4a086c2cf0649035601295eb004a146408b81d301aa0f9c012805b04e205a40b8810d050209dc4fd8e2d03b619ac310814b2006160428b801d23064e920e9c025037b05c40c6c3e71f4505f62c08fac822f03542c0802500b609c413b89fb1c5a2e9406a8281050604340b8816907ce5d3c08b866b1b5e32fc0ca83710a2e24fc414821a822f27ec0b4805b0bd6076c0a58517289a05f206ac117004a016c5d2827102da05a40b8810d050209dc4fd83092caa0f3471683e701aa11340ed861d1cd6063434692230296564c59b819501a61b8c1de82e51f2103561f3802500b605b41e69655174a0a040b48171021a0c244fd82770506045c21e80d50c3a39ac0c6868d24465c6206ac02502d205c402d810d2a8e06f4b128519003a145c2f5832d01aa3c1c75e819b1f7906f6268831c822f009402d827102da05a40b8810d050209dc4fd83092caa0f3471683e700b63e8c22681db2e8e18743468a3103190436012810d03a610e49db82b113f6016c0b085170a32144c00e811726064f2cad583d503fa052c6dc81bd2bd907f65d287af241e052c04b8db92bda5d1c1df8195127e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac04b89ba81f703b45828081015231447a48c2d18ce01f45c18ae901a61e7408883f502ad03b6076801d170503b60768c1d0a26316428c80d30d7e02a4628819304323d24b8780fb065e432c09b8c5f0aa6444451d810f18ce206c1d28c3b0bd6114c1f48593166d04de09b85191e92034c616879d032603b4b878c1d010229fc10180a918a2058c633855f011204ea0b1cf490a3203ec865832f089a0e948db8940826f146406980a918a21a6434f8c67089a146406980a918a21a7c6338f4901f6432ca17832f032603b4b878219183a144c62c86bf18be12e4888810f10360e9461d85eb08a60fa415a8581166d03ee28c80d31e9230b43ce819301da5c3c60e851318b21afc0548c51010229fc10183c52bce50d44328c670d3221f422688c718bd03b60768c670a26316428c80d30d7e02a462882191e9230b4af3837d065e432c51d81392652043462f87850b86063c1b940ed8f4a21ac616838f0e36144c62c851901a61afc054808114fe080c11f80b9219650a434c88c3062a030a05cc61103b502b61f3802c8153048405480810a2e0fd405640a98ae615c405440ad8a2e009405640a981522e0a056cf49185a02b45c1821300fa319c09483a3211644f473240ad9e92020471f81db185a02a405583a51cc902ae0c9808114fe184459440a99e9230b4633837d010229fc04480ad18be159405580a91da209ec75d8c3b03b6122490a84991dd502a66338f49015a317c05580a90c2e020453f808909863aec0ed822f010229fc0448ebb03b630b4633837d1da21e641018c1d02ee28ac3d8813b07d61ff4401825910961f7c90a938d0602311c75180a108fe4efc01080cc815b020453f8c2d18ce0df40c9817901724e9c3fe884b117a238462380b50c8a485493a8259256102ae0408f49185a0df453f827f0156307411781db1f7502ae044837d0f32080c515813b0ffa1a644258013083502a60408a7f01123d24616837d0f32080c93581ad183a317c2b2838b209502060408c2d072e02040f88c2c8103097402d80a918a200940558081136a143c0698c3b0526311c62c875d01f62fe2055cc6701562e0c0548c5104ba02040698c3b28ce0902055c0a918a202ac1078095269604da055c0a90ae63142054c0ab1816020406980a900fa319c34f821d04ba02b460e95cb071a060c167877d0f0e1c941b58c5f13f231644ea8368815b020406980a900fa319c34f825d00b60eec57482090e1e0de409088aa8157020406980a900fa319c34f825d0f3a016c1dd8ae904121b04b5f9435021e0de437e8c1c8153097404080d30f3a016c1dd8ae917060ea408887a50242330c2858c1d06ea039c38d835d0afa302c1aa819f2d8102661bc938a81030eec04085150a2202a427b809881530f9c1dd805b0f56020428a8511015a54b410e8c3b01da07d40fc80a901560fc41ca8023005905560bb8500815b08742c6825d18b231441748b8326ce317c24e89d507ce1054809409998b230ec12e805b0926160462383ed02420264a9693531d0241540a790dd1e4d02661f490148103016c012832f04ba08244da851118b2058c61d825d026204846238081015a2e0c08881550fe21fcc22c87ff013207840d280852a750ba609882090222577c0aa8c670fe2159c45888bd0812317a158c2092576507a14ec417257902e605c81db185a1e64090889e82c71454628405d959a2a9c19f8a7880631b1c2cc8f6507020e94b9f90da805f00bc9ff402dabda530c030829d05d20ac4a61805d208600c4016828304ea19d40b142e9a9860ba4016802501aa12d489b86a712690ba603094c285b314543d586270e090ac627b94c2853b0ac4a6141058b0616141ae853102090a4e10e8464851735f428242799ab20d0468542018e1e0f8a0fec561144506261a0812f12960fbc0c4937b0cfe52e20eac33b1ca9067e34c80c2832f4cfc36480f91029030e3af80c30ec1041608282fa82e3080c04481d4828f40d451b903c8243002403e80090a9a067c090801d0426051c0c281fd02e2156c5418b09032e37e4012800b07d230fc0268e4f074628b41b6876a832f00745848a8307d230fc032819682e307f40a38009024200740cf854d15fe309c53c817101a6080461a821189121a52100c1fd0242002400e854d033e051c0b88b5d14f2309c57f8c55010e0efc01294dd10620fa431d93d7186a310402694e7010a50b4bc78a1882e33154613879914f2007457f8511189a30d4098804d02e2021c654800b27ae4a420b8c213186a144462687ab184e1e6453c801d15fe06141769361188230144188c510c2a14ec13c832f0c8a02d40b881ff158e431c0a0950c83fb051c004854d033b0e641004197809a38e20a3c121028e31542a78c62828f156c2aa8c4e82430024af081970aaa067c004854d0242051c1088c2a828f0a4c28a80d30f2a084c00e8129211606740a38c1d0a1e0de462c83f5129d051e28a80d30f2a0a4c0948213211606740fe8a7d0a1e29ec14e814683fb14540698795052604a4109908b033a145406989c10515067600e8a3f1606011c1ec940f15ee2c14105819d07921c3c245808510ba5bec0fe93ab1096189494e8af28527145409480d305260d446154293803a0d041494121801200740cb8555033e0a2c005812085270d44581428b8422) (q (ReplayFast.packedGroup 6 0x3e8c90a807d0342001a0c8c271079a2e940c841a596ee0abc52f419f83b610f20cbc4c9023a06420b7c2ab21c9056637c93b70872092a0a8ce6f029e3c6a099c6f9276e2d3a08dd7a31a9d039e54f80e702660f9c0dd811a8267039c1f3807900fa19ac3d1800302262e94138806502da0e9450693870389046e17e811281cf4734051c667061502660a8816f1aee04cc08d8d7f00620ce40518d8102b2021c0738bd51a3e4af4430884501322b2c42e9141063203144328805032e08bc5158cf0832f028c0ac808701ce2f5404c8acb01120c420acc15102de35dc099811b1afe00c419c86c1075e028c6c0879501322b2c0738bd504062874af58b5b00963784a3f815924ae16bc2e78cf10fe20e1442188b1117a4cfc27d82c7292211b43858d7900ea17d4922416f82de144c5ad416f80620264565804b023635fc0a88339014636043ca80e717aa080c196954e82a300c404c8cc702a22d6c0cf95ff1a3d05660bb83ad0686012c3ca82030d7e04c492b947f1b0655341b387f10bae17342e7869b013a0284425818b07ee17dc9574151abd6331c08d8d7f014636043ca80e717aa347c043815102b25b141888a2119e1058e0208f3282b3039c5ea809901122b2a0a8c0e70ac22f52051c11b02a221ac68f80871afe028c6a280e717aa00c419f89b310ca1f8404c8acb009e40ba0a8c03101322d6c0cf8d1f07360264018819f22c6347a08dc031013214645ad819f2be6347a073c0e7003a2d6a073d5e11a3e02640cf803081c31fd445a8911014f0ac492b802901c1028e04c8197159502660518d810236347c3cc805b16b608240738d45014e021c01883c900a2218442e87f51222212c37f8d7702a235fc196893702b225b43758cc7025a077c11386bd204235cc67882c7013105466a280a31b02039c08d8d1f010e00c402d8b5b04121e641e488610fea1bfc0b1411b80065dac02d8b5b1a8a039c018805100060cb42f583f881cf0cbc07393791a3d039e02d8150814735148ad8d1f00fa2f5402d8b5b0412029c1d881ad034a124c6b180a30b02039c6bb8131295a28bc44c8cc702de046a073c0a7014618cc3d280e700b62d6c10483b103ce35e438c835d0a061b5c87b9457198e05d451441e7814e028c31980e700b62d6c10483b10aae05e40f841a5835a1e94073915b1a3e01f45ea805b16b6082405383b103ce2c5c2a68d7902f206946b18633014607c620e959b265e33c409781310e36331c92e8d76834b2c5c07381a4835b039c6a2807d08f211ec58b8d63034b45a470f965c833f06940cf8bd51596012c19e82b9041601f49478d80834b067c5ea8acb00960cf415c81e500fa36040cb94d2833f2b2c044833d15960ae4105819f0fbe218c95e83c113660f246c0837506ee35fc3c98cf10d6a1c6c00180c2833f2b2c02582b9019e065e2448d44830302241f5416f82ea05dcab38cf082c714446bb41578b4248d20a8cb5b026f0cf401841078ed21dcc32f40e18f320eacad3939b0eda1afc2d393df0b5e1a6c46f87bb0f6e234c0a888d10c5e038207dcf5d16024604265877b160249fc8c040ed88f2001206bc0d52dad02ee0fa81eb06fe041c07b40b99f8a44e451a40aba3c602ac028804f149902ae53c804d15fd01668e6918d0f52136c4cd97a2800b000c33a80d507ce0014bb78113133650bc9d440059b12009400180ab000a46c4934868b276e0162055c0ab0006009433a807907ce0a0c140802d18d648747068aa31f462f4c69a40ab87ce00940558003022502ae5e995268153035c152408195ca2bbc56f4031806202ac09080ed010229fc0128c3b07ea39942c084891cc500c605c8b83015600c40768b05015231440408a7f017630b43cc8379183a03ec18e8a21059e2fe40ed8c5f13da027c12c8137128a218442e88b522820a6414a8777044e0c7c9608c58826f572c3c29663059e0cbc9ca40fb81da2c14605812f017654b40188c2d06f230743cc80b9170602ac054808114fe30ec9ac93610fe2076c15988431162023495a82652d4e065c8d081f92aa21e142868c58817702e4af08b82817300c40768b050152314405c837d06f630b460e83d118165844af980d281733d2405580ed160a02a462881111b4e064c0188081185a02e460e80bb0a0205e462f8a21063654b47d040bb83b65ab404640b9806203b458280a918a230b4b0480d30f32064cb0b97bb0abe04446618f3d2a5902ae018808114fe03b45828207015231441ba839707460e2c6168b83183a1e64088855f2c1205dc38784c523ba330c069850104b21ff4197952d03b648543668c4701420602018cc67074a319c07d86b500fa2e0c07680a918a2020453f882d18be154c055851118b212740188c3b07ea019425c84891d0e160474840ab98ce01f45c180a918a203ec7a48c2d01da2c14088808114fe0cbc1a48c0b025e04dc0ed80b9015602ec60e413798ce03ec35a807d170602a4628882d18be154c0768025065e1e8404081370e36424c3b0816f09c211bc61d41379e9230b40768b0501523144633807d170604440408a7f040e3074b87882f23bd03ee07d813701da2c1404080a918a23d246168c6700fa2e0c06981db01560c5428589410aa6317a09bc0ed160a020453f80a918a23d246168c6700fa2e0c5748111070646d4b0b80fb03b6) (ReplayFast.packedGroup 6 0x1cc00f853f02ca024465d416580e6054600f884680e7000c0a889eb0006054403983e70c96044a0abcaa314ea0cf4524407382a2055c65d863b0f5e06ac288851507be0fa40b285e102b20b6c378830b0e3a16d499d88c500e6071c5d0858124a62c7a039c63b00162c642bc81a319ee585c03941658f5e480c0b2861d163208cc59141ab997605440ab921d239a05963d78005240616041f38283000d055e0a88cbb0c761ebc00e85190a2e05945d7923303560014901858101aa18740ab8cbf1cae36e20d5c5192399059631d91cd0449055e119930a82a33d24573413d8efe140c2b740ffaa8612f44f840f3803e00a2048c27f0122000c2bb40ef85b65b5a075ccfb277d039e4f883ce81cb000c0ab408fa056396c1298fb0803f0594079801f043a3d2424984f700b601e4077828d0bd60f9c3d5808f231a16040ac86f105b614542888b1d01fe208464f8277195a1d249428cf723ce0bbc124812101d5023e03c80ef0bd613dc10e801f0f561b34073808f01c9039e03c80ef0bd613dc249801f00060f9c07387ab051a5e8c4108ccd027903be1f3816502a2000c00f8f49092613dc02d807903562ba4489935309b206ec07781ac837717442ea80d2835705940a8800301e6007c7a4849309ee016c03c85110b0214540dd84d903821b3425681ab0766101c09e41c18a2a016c03c8b1d02ae1454288940305b2189c3c293370a5506ee24980030f56144400f805b00f21d3c0a68405076e501c41041658006007c1f381ba82a33d240798cbb02a20f9c0b241ab995a0b620b2c01f09ee03bca8341518b020f9c7a480f31976007c51a40ff80b6149c297842b22860e9a079c01f043a13dcb9240d98c2a0e4a05cc5811f95007e00182831e9213dc02d8079003e03642e491a70172024407f80f304a200c432890bf19762c640f4813c81e703fc05c8f49003e03642e491a709ee545c65d80f308e503fe05c801f01b217248d385111e92124c02d807926a65e649e3814b0062121432890188173007c8d3805b09ee124c7a4801f01b217247d187ab01fe5b9458c86cd0b020f9c05c852f1f8903fe288840507ce165c2c080b881b3007c06c83e700da11ca073c51103b903663d58f49092613dc02d807929e201dc5aa842b01e614bcbd194bf0a2a1b2c9a683e9029a052c06c8cbb090a545a06cd6e516323eba00fcf49092613dc02d80790bd60f9c00f80d901ce48747d740d989ee3d2403c85eb02a203cc1f380d9043a32ec03681652a2d007e249815107ce03cc03c85eb1e9213dc02d82df01fe007c0d580e7243a3ec20d5ccbb05761744069401f82a203cc03c85eb1e92016c0188ae902963ec4a93801e81ff01e407985eb1e92124c27b805b01fe32ec32880310bae368207fc3e701fd05461f380790bd63d2424984f700b605442398913243a2ba49a983d7217d054603c85eb00b603fe073921d1f4503ce24994f12961039eb6b84bf1f45030686e800c806b1944018402987ce0032013d16f0399003601a800d004e03049a1802910324c7490040c1801a00d401385b92322179a029cad12a4e03ca01ac027001a00d4bc39010806b00340138ad1065e549c07f4029801a009c5688e6f03be10f40018283050240449008ed9206a093c1a680c12815009e002800d087a009c01490691b7500a6836800d087a2b4401882531cdd009e836800d03be10f4568952703b639bc7ac814b077616c40188dbb004e0a0c13b8ed91f0a0304160400d887a00a4029800d20da00146dd803104a609440d48e6f0f1a4042006c43d03be00a400681db2be617aa006c00300a63a142e4906f0052077c21e8de520220034020802517b639ec9308f59087232ec83880e7083221dc43d89150192090c0698195259a1b7c66f81ab05222fb2006c053022600a492d803500223a14006918d064216ec80881df05a6168c0a8809703820fea0a8c3172965014e014800300a6054430e8231041f0354089415180a6000c01481df087a076c6048cac80a7000c808802903be10f4836802d000a09448228a748053000c9af905103be10f4808820f1db209047378029049e0304029830105de40d404683bd14e63654604904680a710f41078ed91cde03048a39011049e0a240ef8f1b02a2014c51f87c9076a207c1258a591f0a2774a72828120dd0906107935f03be10f41258241005a258a125c277062e099c974420fa022077c21e828304ea083c1258251048241b2125c241000a36ec0184241804a09040fa81ef079909061518fa7285e4842107c1df0026404413f9035087a0ef413a8ddd050639bc0a8824f15f237a40ec921721ca3e9c01887810f0e1c7c6dd841121262dd20f8ca732a66308a0f3c00326f1077e27b80e900da000c80841c588fe4bda0ddc581037506b62c084f481bf0ecc311401f8b020a0c1f38cbb201e076c06f84932a2e5e5489c4007a93645b4ba185ff035a06ec00f866b1a1201f424c87a508ba116c3408ec5202a16dc1dc858b0a121c647279003034244ccac480071f45007e0d6801e83775d0ca4d85ff1b2654ec0d6c0d52935007eba1916d293640547628e4f003e07140d681130cca3e8c6b280c12a2e06ecbc783a0838b526cba185ff1b2654ea0ddce4f202e112c22d900d2a2e1b4c1298fa2835b393c2ff8499050209dc311900322ce))) (q (ReplayFast.packedGroup 6 0x569c0bd804301421efa053cf491a1602545e2805b1aa601cc042c559010902562b980a71576007c27b80d1021e025492340a78a2a35647a48d0b003a2d1c039810d00fa356c5008a03014e143c6a640d19e92342c03e8d5b0ae6084c094908b074633ac1bc8da6814f0824a0f8861122222d43fa886724ae012c0534085840a25cc14e837d08764aa202dc5151e92016c6ad87a50e32145c2b2810d12061254001828507ce001a02dc5170a1e35342b2805b01c21454042819d1a1502165a38d590f2a04c403983bb06820214068805681c3145c5a38f490312342a042cd590f2a2d1c1038a01140601cc685810d2ea2253c43088670096038202dcabb003e079c685805b13d2356a02dcabb00b62d1c0798085030a15b45b0418980e62f1404282090f321ca41dd9461078e219407981fd15750216104879900e61ca41dd9461078e21944028bc5010a06b40c48098835b157cac64189978a01cc042897307761ca438482090f3251841e3885d109621844888845116a1fd44338a011406130c28785651a9a14546ac8279129e029c9c2804b093606249cb88a7271a33aa042c08508f22f14044853f157506ae90e84a91631068eb12849682df0f9c81d4161827e388c24884eb02c21ebc28c801d0b1601e405685ef104203c421596292f2a19ca0b1cad102a104fe002815907ce000c0b780ad24e2058c00281ab027e09d49b2413f82de00140b181a30356024c0568e8524e201e40d680f700b203244e6811319f204fa0d6c005015a18ec98e89ef169d06ae03c93d328320184089925b0c7626b20d1c16f00f2004a0b1c00504fe058a0b7c00502c702b40b1816f00060f9c089927100b106460898b4f231a1ea48f94175815a0a1a040c08125ea0d7a0b7c163015a4c7412f416d87ce2d3a0b1c24715a20f9c0569137037e058c175828727d20b5c4cd8db321e1058e01280ad07ce44dc49a807902b203dc187838b02da0f3429b819082b702b433b40c3ac6e016c55d80890776064c03980c302c60ddca308ceb047e32fc2a8809f02b5058e061963700b62aec044807324fa49ec0adcc8d0142056c69d40c380b62aec18480c30061056e02d8abb011258dc039851701321574b62932119d5030e02d8abb043258dc6ac83bb067e030c05a816303c205d40ad8ddb2471058e02d8abb0112081403983eb1ab6145c04c855d2d8a1844675415b80e64d7c23c82e28187356468585eb2c6e000c6468d0b040a01cc19f941f10ba450402d8abb013e052c113829b0c4a19f469d95270326030c044805b02962aec646809f0432342c039870926923ac43d28ba30082004c79940c39576064c0398d290112025c758402b803a1e741dd807316f200ac3c2870701861c6438d8c39182633640ad885d1096447cad440c396f20eec0398c3f28be4af49528d9a805700745bc820b0f3a1b6c1dd8073068e030c00480a9016200c45f7862d02c605bc61f945f257a157c23484cf10ba30e4370818b144200aa0b7c3bb0db60d1c06180b117de0024018801d16f2082c261879d0a260e942bf80ed186e25046098cd9187214cc4df416387761b6c0588bef001200c405486e30d3e133c61f857f19b1030e0398513186e5a4c34c869f187e1e941d280c282b708141bb83c682a71c3c6cd410d8012593207ac10d0b5902c690e80b1197e091408e942f13464742058c9fb243a32fc19792610f160aa40588060817b0e3444a402b98260cfc676400981ea02f465f921d015a01cc00e85170056002412283e902ce160451a402b96f20cfc5e3400980f2054c04484eb005600742c08edd0012157419f8d4681eb02f465f921d00f20cbc551801d17620224065802b09d600745d88517127a3412065c07300f22a8c00e8bb10112124468180f5038a1f6c3ff85130f5e086409c80ad048a145c087811d07d2059c682830d0b0220842ae84a1095e05d42cf40bd800a0cbc1ac40a9a43a007402d80a9197e0cbc039815302de0cfc61f8b7928be4af443288050fc2158404480bd02b6032c087816282df357400e8bc708f24a6423f8d591a7a02b43d790fc815311e465f87a500fa487402d81390a2608644a1854d0ace054c0b7848b08fe356469e80ad226a02a4bca9515086905be23c80730f3a0cfc5bc843f0916022461d96c5015a44d40ac851f1825054e53a833f157903b630790cc815b000c30e83e7015a198c334833101aa1e140898b4f046216ec29282ab04ee485a056c0ed015903d6101820b176102b60b7849102de068c00180ad01ea054a056c1ab034602b2041c0830c02476a0d5c073087905be06a861d0346000c13b83e7022606ac0d681c1038e530c3318669066216ec1188d4f0f0a0c8c0b741c785020fec1f381a30cd600541de81c7049e094473a41c785060f9c0d191a30502000c635807903f507060d18363087906b606a81ab00e610f4039828107f60f9c14182771f6a01cc0018c6b0c420d5c668946b2a0d06ae1f380d50006404400181a30cd6545c0398fa28347000c0d1979907ce083a0d1c0d50c72068c0018669066248042fe8525098e43444d041a38006068ca9389a0834718e400193c726860ff486880050cda0b720b2c0031f45054601680728123054403c809101e601cc24380308123016c03c8073004a03cc23d848703ce26d4a978d1480e7) (q (ReplayFast.packedGroup 6 0x7a415582db00aa1a1c3c380272a3208d2133c2ab03d21c8455b85c5046b4edc0a84055a42a09a413281e90d0e0b6c393826700aa2adc1d1823526e61daa02ac3d5242a09a413281e90d0e0b6c39382590a320aac05182dd0d6e3adc0438fd90a6a156c13982b5008e009406180cb200a053c02a42db855642720f4c2ab140a0b6c0f487ab140a41048d58269215507a60f4801723a10b6e15589e30f5642aa155c0a31032028c9a1812b01910a8e151899903c707e40f1419184920afc5bb40a3815a1ea44f9813f00920c7c05186670bbe064400186f107ce0b6c089871d0555064609f8049063e199c0ac85df014602b44f987a90e061bc41f382db0322044c38e8365231a0a1c19092c2863f02b49ce87a9086e1ea405686730c6a27cc55b431d82aa0abc58542ab87ce199c056831d0556485c13383cb0f110c761b294b6863702b423c8483223243f45f840ffaa8634dc07f851a80d701ac1c1431996960c5e61f804b04010c56a548d4309910c262e9917483c30c2423e81e086235b6cb6b845b02550036095830d001900ae095921503b5007e00f802a833f007c0cf4157803e055a0f8c01f03e1014e00f8052834b007c0d2402f803e00ba186c01f1589017600f805c820b007c082430b803e4a2202ac01f00a90bee00f846080c7007c031401b803e006a052c01f014902ae00f80aa822b007c08a42f9803e2a8217bc01f1049011600f804485db007c5ac42e9803e3632171c01f0bc900e600f803885bb007c6fc4013803e004a078c01f01e1074e00f81d285af007c29042c1803e17ba150c01f0541045e00f8116856b007caab41fb803e07ea0cac01f03290ac600f951c854f007c9b642a5803e3d4a14ec01f0a950a6e00f83be8533007c94b4295803e3282045c01f01150a4e00f8db48523007c6cb428d803e3662023c01f008d0a1600f8d1284f7007c48541db803e076a13cc01f2831025e00f809684e3007c526425f803e294a12ec01f1509094600f8a7a849f007c536424b803e29ba124c01f14b1091e00f8a72848b007c54d4243803e29c2120c01f148908fe00f8a5a846f007c5494233803e2a1a118c01f1495089600f8aa4843b007c52b420f803e2a8a100c01f157d07f600f8a7483cf007c52441e1803e2aca0efc01f1511077600f8a7883a3007c56741cf803e2a9a0e6c01f1559071e00f8a3e838b007c54641c1803e29020dfc01f152106f600f8a4e8367007c52141ad803e29520cec01f1505063600f8adc8313007c52f4185803e29a20bec01f147905ee00f8a9882f3007c56c4167803e2b6a0b1c01f151d055600f8a46826f007c5544131803e2aba095c01f0931043e00f8ab0821b007c52840e9803e2aaa048c69f08cd007e001801e80db05bc12a80ca803f0f9c27b801f01d201b40488fa281fb2ccc98240f3815a189a070c0ad11c9036e01281611dde03444fd84f70a2e0fa406d81db26ba058a06dc0db0062145c1f4851909ee03440de802b03763f32015c0d3186a308c53a802b197d036e09580d182c21822065c3e71cbd030e0018bca80f326f48e689a080c3030c03e807927a6000c1f387d500c1030e0028581018501860308b4e818702b41d2876506de056493140a79fe63fa42098e4680cb03f474c400b815a036a004d5ff01e604fc004800b00ca01cc6118aa31662012c04ac3e71c71016e1d18213030a15a402d81cf02524d3a02dc3a303a2073c95c87670655002e73d834702c2032a004c0030776002c36d800900e60632005c3bb027e03cc0058abd009214640ab85810a2a0fa4003400b814e016c0b0813f092201f404a8515001601cc06880c3024205f2068c07316962d042ad817c818701cc05e40958776002404a40a780e604fc07980a700ca030c06980bd1691030e09f804900e602b42c0851507d228d205ec33d23fd029e1dd8519014d016e09c805a814f00240b08f3302ce43742c08006812b01cc07980d3157a35747a988db1a79016e0b0967880af02b49ce404381862d1c00183d51a16016c0688d5b00060f5468580c3168e0254021809900e6156c0c4821300ae1a6435680a7040233ac0c18ed30b4627440708cbd017a06ccb3182372af24dcc8fd40e181862d1c10480d11ab61e6403983c910c222d404a8043013214446a68ca90712354a053c0c3168e000c1ea80a680af030c5a3800307aa342c0688d5b0f320254021809900e614446a68131026e015c08780f707d212f4b7540d181862d1c04a8043013201cc03e8bc50222581c68586b50a22353409883a5105a354c1538179091e04dc02b40c38a320252053c1371a1502560538d591e92342c3ce8095178a000c021809900e62d1c0868111168a015c1c18d4d025e32f4b56910c814f02545e28f490186342a04ac01d000602546ca810c812b3564021809900062d1c03e8d5b0d3e01cc28d80a722ce342c1049429012a1b041bc8cbd2b0633aa053c00300fa356c6ac8375012a0f5468540958086026434f8b4700e60f0c104942910be1dc4483855b1989016e1d18bc50086026403983a50716356c0aa8cea8087029c6ad8571014e356c3d2805b2e72010a02dc01f00872aec28a8d5900e602545e28f491a16029c28b810d1366218448888b50fea21745a3820500b6354c0bc96370756130c2878d4d02621db415892570946) (ReplayFast.packedGroup 6 0x5a42898219003a45c406e80f32492101401587a527020bcc1738079042d00ae0568513003a014c06180910192338c44d828b00563f2a079c0ad002a202401685890256285c0cb81a901e614ac5d341a9a7021ac417386a508ed065e9cb919d0516181c309876081bb321496a816909b204cc642815f023a4b542898219003a166c20580dd03ea00440d4819725b20536410814d09a506a6749814d126904ce642815f0a32047496a812702d2144c10c84bb001e135c2cc85e902660c04416805309b2166c29e89228267144c28c8127097a047409995a9034a0f5465f41a5990a4b54003419f8ad2287a0c9c5d10f36064c47f89192efd064e3f187fb045607949ac419180ee35820c5c3a501c9039e20f90dd0d55039607286b5004e0ffc07387652a561e84378835d0e3252fc5e691070b0210f4213915700b9039ea9587a10de20d7438c83ff179a0d3438180270d6a1b6c39480d50852265428a85110a320fa4942841f01563e8c7e88e3d01962c742c780e712120bbc3f682831dfa516470541819e624b8c0da41778a4614b2031c02500c501b6036900682a70dec0a940a9877602a206fc0ad01bd05b600191b6827b02b4a02413b827e067a099c78b0279033605684ee819302b49cf40c5804e0a4a061c0ad0c4502fe0568670814702b44e340a1815a547a048c0ad2785018e0398062811f0afc05f4083804e0ba203cc003010501d605684c080cb04940eb4061837600c202ec30d03c2010a029c0ad2805011640c80c88047009c2f5400b8006008c00582af008a0adc0188c6b00c226f40f48073015a036c02983e700c9014e06d83e70046002c1578045056e00c4635806100ba26f40f48073015a009c0298113217e005411d87372606138c404406580a601ba02ec02300160abc15b8031015a0174030c02700c1002e013800b00c3036c0b6400b801601140309163048d0186022916302960a4403087af00e9018614880ad00bb136c168400b80460eec156800b03b5008e0138061037e008c022805d000631ac11980ad00ca270c11b807900e6175c0b0816f076a0df411f407980c2011402e80ad00ca270c11b951f004e06fc011800318d608cc19f80250186023c1bc837d0e66097411f8313205a094c72e4065804e017400191cd02c22682030c05d015a008c022802722c606e4030807911ca4c9403984a1009e175c032407980c2009c8e6406180460ae4022916300ba02b44e38c7d004e06e40488025063a012c1a18079191201844a08287190651f4001841d1ca501e6022916300460ae4048831d035201e401381b90f2a51fc96e81d28123008c0d482b9008a458c02e80ad138e31f4050809080f3008c15c804522c6017405689c718fa02843d78075035201e45858091803a2e2c0398203009e120c04480cd0fba21e420c40798046052c01381b9057231b419c805d015a01140a4804b004a0d540658e5b0266397403c873305f101d605682fe80bb01148b181da8047093c022916303b602b44e38bf101421ebc039831b004601f44a082430cb2115c5fb402380e601148b181db015a271c5f8824f17da082c01380d30f3a07a402e802515e64904026958b0196028c1be837916e22fac109850f03060a6c34f81d517d2572c96080232a3d0176022916303d201148b181db0f5e093c039831b003a19641218121015a271c5f880a117da009c069805d17d6145c14d845723fa2fdc5108be880bb0df4105879d02ee04ec0c0800301b60f9c3718b4f02dd011601383750316034c03a8091032605dc022824f04060e5c1d28bed03d21e7432c8121030204ec920869f0a2e0312022c39700ea024402e804505660e9417c409183160e5c1d1824280eb0e5c0c5838b032101760c58045056e00c402e8e7b0406064c01380d30f2a0acc1ba812103f6145c09d869f053501761cb81770e1e0114013818b01a60acc1ba8af901220a6c02e87fd1455017601380d30f2a01d435f8234808b062c1d183970486091c102802701a61e741d281e9071606441ba8045034a217448f965902a6145c02e41a5804e034c4258075271a1af436082c72b52092a022c18b072e076c056827b008a17241d18243074a07a4123802701a61e741ba81c7053a0a84b04886103ba2444ad3823483170e5c14880ad07460e2c1d281a503160ae45c582f918e2271c63e80a10386120c03941c3840601cc0448a2b009e5a020c5c1a5074a0e2c1d1829106ea009c11f8233046e09740df833f2a7a217c4838153018a143c119953d10ba081401381bf0f3a02b40e286bf0316189447285c92a2506961d2838b07460dd401382ad055e0be40d2824502621e54387817704920a5435f8075123e054c14682af055a0a4405689c7044a145c15682ed03860c72124c3a3055a06941c582af048a05dc1d282f90e1e009c09883750a260c74048850f051902463ca809080eb1c3c1d8884b00ea0a3c957424396e22ddc1598248846b143c05141e998622ff4159819c832330445f582b30485028e73e8250804f028c01395f303b5009e001802680ab30a415f8250804f009c0f486ad13461102013c1e905561e1c01389e300aa0f9455b4055804e4d0c3c382a903ea07bc34740278a2a015401380a3025500d60b780c3006a355a046c1910061009e0f4802707160bc4046402784ce)))) (q (q (ReplayFast.packedGroup 6 0x28d20a7d5e100fa045a0a6c0a907ce054413b9551001502a600183d5087a01dc1f3814d1f46083c0ab85190151053603b8043091610f2091c27f1d7901deb7183e702463f0a02fc1bb00610036006856728a21d643aa8286801b159ca28807d0eb21d5403b805e800b00140064043800a010a04cc005013100c60028030828f001416c413f800a05da09ec005232d04e600284dc82670014172412b800a0f62091c005220d006e002801a823b0014b1b411b800a33fa041c005010504660028818822f001416e4115800a5512089c00505bd04460028116821700145e64109800a52fa082c005195903f60028ae8810f001404340c5800a0312023c005008d03d60028b1081e700142f540e1800a097a06fc00516d5037600281cc8193001469740c3800a2c82060c00502f102fe0028166817700140b140ad800a2e4a052c00519a9028e0028b38812f00146934091800a04aa03cc00516d901be0028d3080d700146524065800a364202fc097050d01763278066806b0014a7b400f850609fc00794f307ce001413a805d00164854013803504fe0a0c0098003054649946ee82dd01b65e64037807280bb0f9c141800f00ba017c03b82f500b901862c0843c80bf15cc04b405d81b600e47e58e391f9a048412a81648073001452e4035806a003c359827505060b5c13c8fab0016138c2738fc4806b003c35986b705e20bf413a827f0506004c049803509c6036c1f380050016365435b80650bd63e8c90e83111f8900d67d58fa702fe07e40e5400f84ea09fc1418013006a003c02e807d01260fa4178800b004e0bf490a82a32606507435d91390d0a078c9ca8239235e00e4032834b201d0176007803504fe025c02e805f001e00d400589e529ad017e178826b22c6001415a405d85ae0fa413f82830ad6051a007c03502b2003c13f9163050609d400980db07ce3ed402e96db2dae160417b8fc480bb341402f8ce500ba0bc44f68cf280bf0de41bb8d4900fa2efa02ec2f1239d003e02e827f006a004c1f3805f00c21444ba0800f0ed609e2030c03504fe0a0c3c7807d06de1e944a082790865017606d80050b0200d40ac84ed05065b6c0218159087a019c3278fcc806b09fc009803500ba01841f496250a260f82030c27f00d600d413a8283012201e41f4806080f3458c1f480790af1024602e821904fe01ac14180130a72230413c82c10e2a04e4170406b803a017602e83e9006a09fc009876b00d6589437b830e80d7001402e807d050600d40338099014a122c21e8581000a00d4141806700ba01f404c861504fe004c3b583e91f8a00948948d49297e0c4202ec3e904fe458c02e828304fe00d4035809104c207445af8d23004a3154050c00301790246141827f04ea00d402e806b0af2458c03cd3eb1f6901ae3b283e905ae0bd202ec03504ea09fc141801300ba1d9431e81f707d209e404b9463000a5894a2697b3020901761f48005002609fc13a803500ba3ed4b1280f7278a513456a81150879017634894650af21aaa01ac005004e002c01a807904ea09fc009800301ee49946ee805d0216011c062808b022201ac1f38b98806b001403c827504fe0a0c00980270016000caf580f70546499404896830c86268c10682d3056a46bc01a4091a8c6439405d812321c5022e045808d800a02345dc82b90309023615e82bb0311022e002808c80f301f403c827f0506004caf0801d0ed6022c00283e90026002c01280470006020c0c88af10e22053c747408b800a09fc009876b2bc20fa404381092cfa0c3a03cc00504ea09fc0058027242a022c0488083014200741f4800300f2406a050c28304fe09d4045800b0122001423c83e9012e0b5c1378115028d024613a827f050601f431e827928c5022e00580031bb901760028099001637740454023800a008a022c045000600ca022c0050089015e02e8005800a015c05683e71246160409f4079853a11fc07e40578146015a02cc24700a2055202bc00321e2015c1f380db0226128407083010b76353c46287af1e66046c1164057a1e205d4002c161000901261078d0f1a1a341c5718b30800b000c00240159f6a00549e3800a800b001402487a902b6015c3c3863b00b2268202bc25b000b0f9c08991cd0009002686884a4800b015c05080051592002a002c00508f20f9c08980a301c25e649d496d70011018616b8fc4807f086401f405387ce393a01fc139003e05ca015cc3f16f24a64611401f82d6144c10c801d023a14640af801f0b02160c015803f062a180c2cb859d0a5e02fc36c805300ba32cc2648dcd07aa04ea029c5970c0642e4211924901e900fe00f8581190a4b5401f80ad226d00fe00f8581190a4b54060805d21ce002c709401f803e00ae28c8032803f0694642815f0a324b540158073060245c465f80b1003e0bbc949826d0231007e0158519034a0c048b88cbf024e007c0b6813c803f00ac28c81a5060245c465f80730266057c96a812702d200741779293003e25d430f8cf300d900ae180802b0b2e04cc0d28c8502be146408e92d5024e05a4289821922e200fc924948b060e4924089849700a61d940a640538b8216642cb8ea701be479c83a825500c100fe2cb802d0b12272c056800d142e19040ff847703da171c2e1803e80570c040998c8502be146408e92d5024e) (q (ReplayFast.packedGroup 6 0x6cc07081c10c5a071c0058229052d0016002801b800e0872002c005045e0902002c1e7003e05f42b080e10c2a006c3cb82890a3a447412c80050a1e15940de829f242a08c404884e4800b007c0be837b0ac203845ee892911161e5c30a911d03ce09c4ac8844500d217e441b88270f86108422583e70009006e00f817d01c2006c30a85610073191405a80e10f2e007c0be921524ea096488e8240803f001c10e95e1003e145413885110071007e0d683a3003e09c403ac00f1d55007e0708615003e1a7c39f8925124e244447c86e503cd00e60de80390482007c26180e10ab625dc494887d0a5204342b483e9074640e201cc03907220b5201cc01f01c2070407a862d0ab601d4086803911e901d61c885691f7500e624381e6803f05541bc824106ea038410980470c2a0b540e0801f00724c244a6810d142e213c118403983064c540708039142e350c118884f00fe043201cc18704fa019a00fc0e109860dd41bc824105aa070431686150426060c1d5879726d204b400f8093142226240de819f03661b1408697810e1a213c24e80c7000208c445c8479262e13fa00fc21306f209049b480e10c5a18540c18375262a0eac3cb9309021a1c344278231003e004424f8143028210b40de81b308e21b1423c8000803f084c9b5937305de09aa00bc6bf2b75003636083390611001e0068581001e001c04783a5128251c4a288922800f1e9401c80a1074a187c00f842d002e22146e8800d0122117c31483e91e92000c072807d0b1603c4164800700ea146c799849703020dc203ac00d0142007c1d2807b1e92000c07280390a262e7c489401f801a0e9404880a51372028401c800301ca1e9404e8741015e11dc04d81f901a2007c28d8075110a0404b3e80f6803f007c6f440af8e361d043c2800d074a024405289970072039423183fd015e162c28d86a3003e03da057c00d074a0244052899707fa171400180e50072498428d409b813a1d043c2800d074a024405289b90142000c07280390f4a087c23b81ef03f202cc057809b173e0ca406a851b1dce37a204dc7a5013601f45d1409d874a02944cb803907d2026c07287a500fa06dc5d48451013902961d2861f0f4a16641619380814300341d280910e3220b4050845d2c3a26e2050c7a5074a03944168719036e00e41f4861f013601f41ae91f507ba141c36c85c12aea02767a4800b01ae052c0218b7903fa308c08e80ed17dd026e006809b258a024204dc00f074a1d943d287630e2e0b0c001916701ca00e403e83e905e2526c2538371032a125c044956a811f00e41f440578bae017a01cc6b9001e01f42b8851700ae0f9c047818b1e92000c00380d5007206ac14e91b90101023e2b8800d01220f9c287845b24924d0c007800b258d015e2b892ca801b1e94006818b00ae250c06680db0299015e012800d031603cc0a6400d80ae15c4006808f07d20272047c3a50f4a1d7c38b808f28a2100a006c057001a026c04ec00f226d026e02b857107d1015e04787a50b1a07bc1d2818b29e61d8c4c692db15ae0fa41f9852700ae103a047cc210f4a159c2c681ef03d652bc38c83e70316113435887570596186c0478451084a054402b843c811f1c643b087630d620b2ca2a864108a211d203cc0a5066e037a038c1ad066e05ea02ec65500b9019619783d50a26145c28c8f33097a068a020ce1704aa3c1a01fc3e7295500b6016858101f500860328b4b0a3201c468780211aba0cfc61f4021822200840388d0f0402010c4b2886112221e7c0328b4b0a26354428c95a71ab900860388d0f0402010c4b288650fc2218442288b5011e1e7c0328b4b003a2f245048073003e144c1c18103011240bc6a88021256e154402081e50136027401f80791981023e021808f1aba02842e98c3e814301cc08880711a1e0804021832f12ca218c47c8065169600745e4947512f2041c69f8c8f242a09641328cb919dd023e0328519169501e69b786c5267e16c41268d6b044203e427f4071808630fc0328b4b07aa0d4c6ae85d3059a1ecc00e8bc9040201cc044812323f10196032814900e202dc61f40718e26019618b807100ca010c1a78c150402081c021834f068a30fc6ae8cc10ba655b2032c3170402010c039806480e30c5c100804300e60f54032cd0f0f3e044405f403580fa053caf0803500f201c40c680651a6635743cf804d091a02fc19e80d280e301e4af0814f003a01f4047806f021e343c24680710325023e0a780a100fa01e41a08035026608241e4808f0d3a260c08d40bf84120f2443087f504ad028603e8110811f01f40a78079017e08440214079803a01f4af0803516de01c400e807d00f22d2c10e95e1167a00d42798b6e806b1eacaf0814f003a01f401280a1006a023c0ad8053164a1b340738079167a08743cf85d512de082c02d89b1058a2c4c5ab81090216485432282650649039e03e95e1003a009401a80a1011e056c0298b25029e01dc28a833d00de348c2ea805b058a042c0ac85110b0212e4073408f803a00940a7807700fa2c240ce804d0b02048471f4035803a00940a780a100ee11e4af0807d065e00d40188b09186206743cf804d2eea07940474035803a02840a78025006a14440a592492dc9028600e80252bc2053c03e8d0f187e08040508b4a82b7013c17d415787ce) (ReplayFast.packedGroup 6 0x21845bd8845116d00a61ba801f000e2dd40028265003a008c00b800100622e1c592808909161b9c0268318800b008c00f80270062005c3cf80070002005404f802916ea00ac5c380890916154495b8b250fb24504002402b804e005c1be8b7506ea027c018862d0f3e517c185848d034e1034a698b73065e0722014c023002a007c0138001002e082400380312476219443188f9006228cc012cb87006204842458a228047007c01281fd004e008c03b401f8002005c10480070062034c1a0801f005e009407981fd003600cc1588029005648ea019c3a305aa0a9c0b7402981a6001c00f800103fa005c00d8341041200c415880292d72143c02a402f803e000400b80d306820824018800b2cca00940fe802b996211e403b401f803e034c0188001002e27040038c3f1322218c47c82bf04121e7c09e8d750242122c00a839306ea0b54879401f8062000406980171382001c01540058716001400ec2cf12d607cc1b5400584b209948b08014800300748b18005002e082c0238007161200c457d848d02564a6456f8001027e012a000c007008e005c00f940f161200c4002929915be04ac57d848d07561e5c01c8b0305aa1c3400a862d00ce000400181050d7a051a00ec00706ea007400b8047003f00141058b09006204ac090848b072500760038b09000a00c41ce838715be05c457b40159e92005400e8025005e00dc01d804f0016025200ac03b000e00dc00b802f0016007c03583e70066005200fc02f0076175401b848d009e001c00b800b07ce00cc0338615172e0224373833d067e2c4c28c801e8067002c019403b800e00dc00b80430076323c94c8b8c8077005c01b802f001600740128003017a2c3200ac3e7015a4af41be80890ac2219440680151f6900de0ef800b07ce02ec0178007046e18540338033820a098c06b402f8062093c7a4802f091604ea017c00b004704841f380b8802b11e413f803e802700c403c83430672030a008c2a501a5002600880db060e000c1808009024e4e6400580070a264d8c041807300464f1c58040098026000c1ea82ef01b60044013800b002e031402391cd068243740399517001208546c3401380060f540038301060e004c06d8011002a002c00b80c5008e020c07183411d963974039900b00920a9a00ac301002213a409485150a1e01cc00183d5000e036c07980170116045c1be80148023000c86e8013006e00bc00883071f963e8c7e88eb50dc600cc1808fb48067001c39a81a1006a2f9a008c0db006614642888010806f00cc86e8fcc805f160401780a88043019c00380430c2a0082019c03b02b2011400180d5006614642888515006d0116009815680771604022403787d2042c8d28975015638e2008c3070022000caf98a0520820f9c07783e703563e8a008c0030a2a1eac003805700a20044bdd803b006e084c0d785dd22d64c2409a845b07d2009ca8340518f560c1c0284057860a0144bdd803b006e06c2028d3b9208213c200fc1bf172a329c027801e809700647614049809e0144002403d88f217240a6805c8053005c043808b018a045cb048046803300641d1807480330cbc00c802907460cbc489851b04261dacaa18543173e1dbc01e4029865e0494094811f1226146c109805b0dae550c0a28b9f047a17144ec859a803f122c024401981b60ed200bc01f000e015c014804b003a086402c8017009e043c0e781890abe01a407981310d3e144c09b8985122e243c45c887d120e00640a980e9048a063c1178a21064d01a628c804a802f012c28c800700420164682804b003a2ec4039820f00ae007c68680690c2a4b7c28990ff18f6341c47b80b11222005a02cc517009700a400f8059041e012c5984059803e013c02c40498c2a1002014c0db00ae007c034802900f601242ea841910fe21ec43c87e3122a23dc03886150ac201bc40e801d011901c602b8069000e007c0878285019e110c40e406f8baa1e5c30a881d0cae009c06282bd0eee0a748ba4049800e007c010855b1a0a143c28b851502260122034c4870916083a02bc007003e03740378043009e01a402b80990ab600a4038802500f716041f38e7280e31464003806f00ae0264021806901ba007c02780c902261e5434f841910f624544a893a301fa144c04b40578a2a145c02b40698912037202bc0a301ba04e400f8043009e001c03780c901fa044c3ca91050a1e025a00fc01f000e30c200fc2470062308c246801f0db6044c02b860f00d230a4038801d16ee01ec28b8c2680f71e6c34f855f2746243c48a890711f24df439c40719846091c018848d003e1b6c08980f303e20094745858102423a52034cc2300061ca41238031003e1b6c08980f30a262be40f88025073e2ffc2878e41028a56ac35d80831d35015e12380311846123400f86db022603cc0908615214d007e0698515003e03140f88025033100e628a85111951007e28c80d280371b6c02b400d80e20a64002c007043a3d240708615001a0014086801f02fa05541be808524de03d401c8230801b0014086801f02fa156400d4005800a07040708069072e57cc56a81ad038e06cc4d4890d001901a6003821d003e05f400280f502aa4af442e914100f609046688a2104b201a203dc007043a007c0be800501ea055495e885f120e0df434b80e080d3))) (q (q (ReplayFast.packedGroup 4 0x379c10d8114800f00341408006801b000c00483e7001e036c0098021004a002c002c0052bd6007c0118001003a00540068052800b004c0798017000a05bc1de838300a63b2400e819b076a022a012c02101ee003c06d8eb51f6a3bf47d18f490336004c00c80650101008600780db002603cc1ba82eb050209cc1d183972636005c012800b0042545c5809181014e00b40754025802e004c07996d700ee3e8c6c3930d004211e40a583710062017c7ce4013804a056401286fb0dde1ad40a38012804f01041c140138026001a012c0090006146400995f3004e14541f480631f46589458c80ff023212a2009c5190a2a0fa406d8027003a38e2006c013057a0032005c2890015005610a80148047377400a4021aaa2005200fd0a5002900760248000800f01cc010400580360312000cf490002005c104801f004e008c012801d002e00941bc8375000a008c018879f000e00040148c1305aa04f400a848b044620ac600822700062252014c01f004e008c018848d0a2a048421e83e90171009601a80058046007c0138001002e08240038031000a48ec4328025002e0004104801f004e0014011801d8062048424580d8800b0014011801f004e000400b8209000e00c41ba8b7504ca0074014837d16e6122c30a8333025e5becb3286f50eee) (ReplayFast.packedGroup 3 0x174c013801500a63ac4008819b03b2045200ac01304aa003400a8e0a8003006c0018007060e036c00c8009000257ac8df81d919b2517c38d86ce8037000c0038307001e036c00c8009002603cc7d0806d001a00040fe8b792bd646fc6f48dc1043632fc2c38dda80330024003801301e600640b780db001e0c1c00182f11c823af47838faf003a066c00695eb06e24edc6b7815d2391006600480070026017c0dd801b0182013c06d800f0006032c7058053001a0c1c70b801583360452006c0131b2a0062004c303000f00240068073002603cc1f38fcd000e036c006804300e600f40304007801e001c00680730026)) (q (ReplayFast.packedGroup 1 0x64000816f01b6003c18380031c823af47838faf033600341718bc716f257ac19f8016800300640218009000e004c07980db001e0c1c001801b0002) (ReplayFast.packedGroup 0 0x1c009800100e6002c06d800f060e000c18180048003001c00980f30012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41749 : (runProg 6 (evenMask 217) (s41749,get4 s41749 0) p41749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h82 h86 h88 h90 h100 h102 h108 h112
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s41749 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,Z7630,(R u1 Z3 1)⟩,⟨(R u15 Z759 15),(R Z4577 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1810,(R (R Z5237 u84 84) u100 100),Z1810,Z1810⟩,⟨(R u113 Z2733 113),Z6647,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3665,(R Z7766 u34 34),(R u65 Z239 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z4782 u84 84),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2036,Z5458,Z2036,Z2036⟩,⟨(R u49 Z2921 49),Z6852,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3842,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z4931 u84 84),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u108 Z2217 108),Z5707,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3116 108),(R Z7088 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4144,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5068 u84 84),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u112 (R u108 Z2491 108) 112),Z5851,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨(R u127 Z3250 127),(R Z7444 u34 34),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3519,Z7670,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4668,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,(R Z5257 u84 84),Z1897,Z1897⟩,⟨(R u86 Z2794 86),(R Z6765 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u15 Z309 15),Z3697,Z7813,(R u15 Z309 15)⟩,⟨Z1174,Z4848,Z1174,Z1174⟩,⟨Z2090,Z5501,Z2090,Z2090⟩,⟨(R Z2987 u26 26),Z6894,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z492,Z3874,Z492,Z492⟩,⟨Z1381,Z4988,Z1381,Z1381⟩,⟨Z2303,Z5736,Z2303,Z2303⟩,⟨(R u127 Z3164 127),(R Z7134 u34 34),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z691,(R Z4228 u84 84),Z691,Z691⟩,⟨Z1542,Z5122,Z1542,Z1542⟩,⟨(R u113 Z2537 113),Z5931,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),(R Z7501 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z141,Z3561,Z7705,Z141⟩,⟨(R Z969 u81 81),Z4736,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u38 Z1940 38),(R Z5285 u84 84),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2849 127),(R Z6803 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z365,Z3737,Z365,Z365⟩,⟨(R Z1203 u22 22),Z4876,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2135,(R Z5616 u100 100),Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R Z6961 u34 34),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z555 79),Z3976,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1413,(R Z5014 u100 100),Z1413,Z1413⟩,⟨Z2341,(R Z5768 u100 100),Z2341,Z2341⟩,⟨Z3208,(R Z7317 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z711,Z4368,Z711,Z711⟩,⟨Z1627,(R Z5151 u100 100),Z1627,Z1627⟩,⟨(R u113 Z2634 113),(R Z6310 u34 34),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3325,(R Z7521 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z3616,(R Z7744 u34 34),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R Z1046 u22 22),(R Z4758 u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2009,(R Z5305 u84 84),Z2009,Z2009⟩,⟨Z2885,Z6830,Z2885,Z2885⟩⟩,⟨⟨Z394,Z3794,Z394,Z394⟩,⟨(R Z1287 u81 81),Z4908,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 Z2173 108),Z5661,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3080,(R Z6999 u34 34),Z3080,Z3080⟩⟩,⟨⟨(R u108 Z600 108),(R Z4056 u84 84),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1470,Z5042,Z1470,Z1470⟩,⟨(R u38 Z2368 38),Z5818,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3226,(R Z7360 u34 34),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z732 15),Z4496,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5186,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2678,(R Z6538 u34 34),Z2678,Z2678⟩,⟨Z3397,(R Z7563 u88 88),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,Z7641,(R u1 Z9 1)⟩,⟨(R u15 Z764 15),(R Z4587 u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1814 u100 100),(R Z5242 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2744 113),Z6713,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3675,Z7770,(R u38 Z262 38)⟩,⟨Z1129,(R Z4803 u100 100),Z1129,Z1129⟩,⟨(R u38 Z2043 38),Z5463,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u113 Z2946 113),Z6865,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3848,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1337 90),(R Z4936 u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u108 Z2224 108),(R Z5712 u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3125 63),(R Z7097 u34 34),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4164,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1529,Z5090,Z1529,Z1529⟩,⟨(R u112 (R u108 Z2497 108) 112),Z5860,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨(R u127 Z3256 127),(R Z7449 u34 34),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3525,Z7684,(R u1 Z92 1)⟩,⟨Z922,Z4688,Z922,Z922⟩,⟨(R Z1919 u102 102),(R Z5262 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2811 63),Z6775,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3706,Z7832,(R u79 Z334 79)⟩,⟨(R Z1180 u88 88),Z4853,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2107,Z5587,Z2107,Z2107⟩,⟨(R Z2991 u26 26),(R Z6922 u34 34),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u90 Z504 90),Z3878,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1390,(R Z4992 u100 100),Z1390,Z1390⟩,⟨Z2318,Z5741,Z2318,Z2318⟩,⟨Z3177,Z7146,Z3177,Z3177⟩⟩,⟨⟨Z695,(R Z4248 u84 84),Z695,Z695⟩,⟨(R u86 Z1546 86),Z5132,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2546 49),(R Z5990 u34 34),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3295 127),(R Z7505 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z150,Z3579,Z7727,Z150⟩,⟨Z978,(R Z4741 u100 100),Z978,Z978⟩,⟨(R u38 (R Z1950 u34 34) 38),(R Z5290 u84 84),(R u38 (R Z1950 u34 34) 38),(R u38 (R Z1950 u34 34) 38)⟩,⟨Z2859,Z6815,Z2859,Z2859⟩⟩,⟨⟨Z372,Z3742,Z372,Z372⟩,⟨(R Z1257 u26 26),Z4884,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2146,Z5636,Z2146,Z2146⟩,⟨(R u127 Z3049 127),Z6979,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z565,Z4000,Z565,Z565⟩,⟨(R u90 Z1424 90),(R Z5019 u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2345 u111 111),(R Z5773 u100 100),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3212,Z7340,Z3212,Z3212⟩⟩,⟨⟨Z717,Z4440,Z717,Z717⟩,⟨Z1631,(R Z5156 u100 100),Z1631,Z1631⟩,⟨Z2647,(R (R Z6362 u34 34) u88 88),Z2647,Z2647⟩,⟨Z3351,(R (R Z7525 u34 34) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3620,(R Z7748 u34 34),(R u1 Z200 1)⟩,⟨(R u86 Z1053 86),Z4765,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2016,(R Z5312 u84 84),Z2016,Z2016⟩,⟨Z2896,Z6838,Z2896,Z2896⟩⟩,⟨⟨(R Z402 u88 88),Z3811,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1318 90),Z4913,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2177 108),(R Z5667 u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3095 u44 44),Z7012,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u108 Z606 108),Z4080,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1493,Z5050,Z1493,Z1493⟩,⟨(R u112 Z2378 112),Z5823,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3232 63),Z7380,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4516 u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),(R Z5209 u84 84),(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),(R Z6543 u34 34),(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,⟨Z3415,(R Z7588 u34 34),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R Z7645 u34 34),(R u65 Z24 65)⟩,⟨(R u79 Z787 79),Z4632,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1825,(R Z5247 u84 84),Z1825,Z1825⟩,⟨(R u38 Z2756 38),(R Z6721 u34 34),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u86 Z276 86),Z3682,Z7792,(R u86 Z276 86)⟩,⟨Z1136,Z4811,Z1136,Z1136⟩,⟨(R u112 Z2064 112),Z5481,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2955 113),Z6870,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z472,Z3860,Z472,Z472⟩,⟨Z1345,Z4963,Z1345,Z1345⟩,⟨(R u112 (R u108 Z2274 108) 112),Z5725,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u63 Z3138 63),(R Z7118 u34 34),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z669,Z4184,Z669,Z669⟩,⟨(R u86 Z1534 86),Z5097,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2514 49),Z5872,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7471,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3546,(R Z7688 u34 34),(R u65 Z117 65)⟩,⟨Z960,Z4703,Z960,Z960⟩,⟨(R u38 Z1926 38),(R Z5267 u84 84),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u63 Z2821 63),(R Z6783 u34 34),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3716,Z7851,(R u79 Z343 79)⟩,⟨Z1189,Z4858,Z1189,Z1189⟩,⟨Z2115,Z5605,Z2115,Z2115⟩,⟨(R u90 Z2998 90),(R Z6947 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z519 15),Z3882,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1399,(R Z5002 u100 100),Z1399,Z1399⟩,⟨Z2327,Z5751,Z2327,Z2327⟩,⟨Z3194,Z7167,Z3194,Z3194⟩⟩,⟨⟨Z703,Z4328,Z703,Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5138 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6063 u34 34),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3299 127),(R Z7510 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z161,Z3596,(R Z7734 u34 34),Z161⟩,⟨Z988,Z4746,Z988,Z988⟩,⟨Z1984,(R Z5295 u84 84),Z1984,Z1984⟩,⟨Z2872,Z6820,Z2872,Z2872⟩⟩,⟨⟨Z377,Z3763,Z377,Z377⟩,⟨(R u90 Z1264 90),Z4889,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2163 108),Z5644,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3057 127),Z6988,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z586,Z4020,Z586,Z586⟩,⟨(R u90 Z1436 90),Z5031,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2354,(R Z5778 u100 100),Z2354,Z2354⟩,⟨Z3217,Z7346,Z3217,Z3217⟩⟩,⟨⟨Z721,Z4460,Z721,Z721⟩,⟨Z1655,Z5170,Z1655,Z1655⟩,⟨Z2664,(R Z6411 u34 34),Z2664,Z2664⟩,⟨Z3359,(R (R Z7530 u34 34) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3647,(R Z7753 u34 34),(R u65 Z221 65)⟩,⟨(R Z1075 u81 81),(R Z4772 u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2025 u111 111),Z5443,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2906,(R Z6842 u34 34),Z2906,Z2906⟩⟩,⟨⟨Z406,Z3823,Z406,Z406⟩,⟨(R u90 (R u82 Z1323 82) 90),Z4920,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2187,Z5690,Z2187,Z2187⟩,⟨(R u108 Z3105 108),(R Z7054 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 Z611 108),Z4100,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1497,(R Z5058 u84 84),Z1497,Z1497⟩,⟨(R u112 Z2386 112),Z5830,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u63 Z3237 63),(R (R Z7401 u34 34) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4536,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1772,(R Z5214 u84 84),Z1772,Z1772⟩,⟨(R u49 Z2706 49),(R Z6559 u34 34),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3432,(R Z7593 u34 34),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3505,(R Z7650 u34 34),(R u65 Z30 65)⟩,⟨(R u112 (R u79 Z791 79) 112),Z4652,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R (R Z1844 u34 34) u44 44),(R Z5252 u84 84),(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R Z2775 u22 22),Z6737,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z300,Z3688,Z7801,Z300⟩,⟨Z1153,Z4836,Z1153,Z1153⟩,⟨(R (R Z2079 u100 100) u102 102),Z5491,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2965,Z6881,Z2965,Z2965⟩⟩,⟨⟨(R Z484 u26 26),Z3864,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1366,(R Z4981 u100 100),Z1366,Z1366⟩,⟨(R u112 (R u108 Z2287 108) 112),Z5731,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R u127 Z3153 127),(R Z7129 u34 34),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z683,(R Z4208 u84 84),Z683,Z683⟩,⟨(R u90 Z1538 90),Z5116,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2531 113),Z5907,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3268 63),(R Z7490 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3555,(R Z7693 u34 34),(R u65 Z128 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z4728,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u38 Z1933 38),(R (R Z5272 u84 84) u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2840 127),(R (R Z6796 u34 34) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z353,Z3722,Z353,Z353⟩,⟨Z1199,(R Z4863 u100 100),Z1199,Z1199⟩,⟨Z2130,(R Z5611 u100 100),Z2130,Z2130⟩,⟨(R u90 Z3010 90),(R Z6953 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z544 79),Z3886,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1403,Z5009,Z1403,Z1403⟩,⟨Z2331,(R Z5763 u100 100),Z2331,Z2331⟩,⟨Z3198,(R Z7308 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z707,Z4348,Z707,Z707⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5145,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2623 113),Z6155,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3319,(R Z7516 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z165,Z3604,(R Z7739 u34 34),Z165⟩,⟨Z1023,(R Z4751 u84 84),Z1023,Z1023⟩,⟨Z2002,(R Z5300 u84 84),Z2002,Z2002⟩,⟨Z2881,Z6826,Z2881,Z2881⟩⟩,⟨⟨Z383,Z3771,Z383,Z383⟩,⟨(R u90 Z1271 90),Z4901,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2168,Z5655,Z2168,Z2168⟩,⟨Z3068,(R Z6994 u34 34),Z3068,Z3068⟩⟩,⟨⟨(R Z590 u44 44),Z4040,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1452,Z5037,Z1452,Z1452⟩,⟨Z2358,(R Z5786 u100 100),Z2358,Z2358⟩,⟨Z3222,(R Z7355 u34 34),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z727 15),(R Z4476 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5178,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2668,(R Z6495 u34 34),Z2668,Z2668⟩,⟨Z3392,(R Z7553 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3654,(R Z7758 u34 34),(R u65 Z232 65)⟩,⟨(R u86 Z1110 86),(R Z4777 u84 84),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2030,Z5453,Z2030,Z2030⟩,⟨(R Z2910 u88 88),(R Z6847 u34 34),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z426 1),Z3829,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1327 90),(R Z4926 u84 84),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2211 u44 44),Z5699,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u108 Z3111 108),(R Z7083 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4120,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,(R (R Z5063 u84 84) u100 100),Z1504,Z1504⟩,⟨(R Z2399 u102 102),Z5844,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3242 63),(R Z7413 u34 34),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4560 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1789,(R Z5219 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2719 49),(R Z6566 u34 34),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3437,Z7620,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3455,(R Z7633 u34 34),(R u1 Z4 1)⟩,⟨(R u15 Z760 15),(R Z4579 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1811,(R Z5239 u84 84),Z1811,Z1811⟩,⟨(R u113 Z2738 113),Z6663,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z244,Z3668,(R Z7767 u34 34),Z244⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z4783 u84 84),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2037,Z5459,Z2037,Z2037⟩,⟨(R u49 Z2932 49),Z6859,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3843,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z4932 u84 84),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u108 Z2218 108),(R Z5709 u100 100),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3117 108),(R Z7089 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4148,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5070 u84 84),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u112 (R u108 Z2492 108) 112),Z5854,(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨(R u127 Z3252 127),(R Z7445 u34 34),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,Z7671,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4672,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,(R (R Z5258 u84 84) u100 100),Z1911,Z1911⟩,⟨(R (R Z2800 u102 102) u114 114),Z6767,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩⟩,⟨⟨(R u15 Z320 15),Z3699,Z7817,(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),(R Z4849 u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2095,Z5506,Z2095,Z2095⟩,⟨(R Z2988 u26 26),Z6897,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u90 Z495 90),Z3875,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1382,Z4989,Z1382,Z1382⟩,⟨Z2304,Z5737,Z2304,Z2304⟩,⟨(R u127 Z3165 127),(R Z7135 u34 34),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z692,(R Z4232 u84 84),Z692,Z692⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5125,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z5943,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨(R u127 Z3292 127),(R (R Z7502 u34 34) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z146,Z3572,Z7709,Z146⟩,⟨Z975,Z4738,Z975,Z975⟩,⟨(R u38 Z1944 38),(R Z5286 u84 84),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2850 127),(R Z6804 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z366,Z3738,Z366,Z366⟩,⟨(R Z1205 u22 22),Z4877,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2136,Z5626,Z2136,Z2136⟩,⟨(R u63 Z3030 63),Z6971,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z556 79),Z3980,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1414,(R Z5015 u100 100),Z1414,Z1414⟩,⟨(R Z2342 u111 111),(R Z5769 u100 100),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3209,(R Z7322 u34 34),Z3209,Z3209⟩⟩,⟨⟨Z712,Z4424,Z712,Z712⟩,⟨Z1628,(R Z5152 u100 100),Z1628,Z1628⟩,⟨(R u113 Z2635 113),(R Z6311 u34 34),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3326,(R (R Z7522 u34 34) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z3617,(R Z7745 u34 34),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R Z1048 u22 22),Z4761,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2010,(R Z5306 u84 84),Z2010,Z2010⟩,⟨Z2886,Z6832,Z2886,Z2886⟩⟩,⟨⟨Z397,Z3797,Z397,Z397⟩,⟨(R u90 Z1315 90),Z4909,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u108 Z2174 108),Z5662,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3086,(R Z7000 u34 34),Z3086,Z3086⟩⟩,⟨⟨(R u108 Z601 108),Z4064,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1471,Z5044,Z1471,Z1471⟩,⟨(R Z2371 u48 48),Z5820,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3227,(R Z7361 u34 34),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z734 15),Z4504,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5190,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2694 u100 100) u114 114),(R Z6539 u34 34),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3399,(R Z7566 u88 88),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3463,Z7642,(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R Z4588 u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1815 u100 100),(R Z5244 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2745 113),(R Z6717 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u38 Z265 38),Z3677,Z7772,(R u38 Z265 38)⟩,⟨Z1130,Z4806,Z1130,Z1130⟩,⟨(R u38 Z2046 38),(R Z5466 u100 100),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2947 113),Z6866,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3854,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,Z4955,Z1341,Z1341⟩,⟨Z2229,(R Z5714 u100 100),Z2229,Z2229⟩,⟨(R u63 Z3126 63),Z7100,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4168,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5091,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u112 (R u108 Z2498 108) 112),Z5861,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨(R u127 Z3257 127),(R Z7450 u34 34),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,Z7685,(R u1 Z104 1)⟩,⟨Z934,Z4692,Z934,Z934⟩,⟨(R Z1920 u102 102),(R Z5263 u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2814 63),Z6776,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3708,Z7838,(R u79 Z335 79)⟩,⟨Z1181,Z4854,Z1181,Z1181⟩,⟨Z2108,(R Z5598 u100 100),Z2108,Z2108⟩,⟨Z2992,Z6928,Z2992,Z2992⟩⟩,⟨⟨(R Z507 u66 66),Z3879,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1392,Z4997,Z1392,Z1392⟩,⟨Z2319,Z5742,Z2319,Z2319⟩,⟨Z3182,Z7148,Z3182,Z3182⟩⟩,⟨⟨Z696,(R Z4252 u84 84),Z696,Z696⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5135,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,(R Z5991 u34 34),Z2594,Z2594⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7506 u88 88),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨Z158,Z3589,Z7728,Z158⟩,⟨Z979,Z4743,Z979,Z979⟩,⟨Z1977,(R Z5291 u84 84),Z1977,Z1977⟩,⟨Z2866,Z6816,Z2866,Z2866⟩⟩,⟨⟨Z374,Z3747,Z374,Z374⟩,⟨(R Z1259 u26 26),Z4886,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2155,Z5638,Z2155,Z2155⟩,⟨(R u127 Z3050 127),Z6981,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z567,Z4004,Z567,Z567⟩,⟨Z1430,(R Z5020 u100 100),Z1430,Z1430⟩,⟨(R Z2347 u111 111),(R Z5774 u100 100),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3214,(R Z7343 u34 34),Z3214,Z3214⟩⟩,⟨⟨Z718,Z4444,Z718,Z718⟩,⟨Z1644,Z5165,Z1644,Z1644⟩,⟨Z2652,(R (R Z6363 u34 34) u88 88),Z2652,Z2652⟩,⟨Z3352,(R (R Z7527 u34 34) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3642,(R Z7750 u34 34),(R u1 Z201 1)⟩,⟨(R u86 Z1057 86),Z4767,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2019,Z5431,Z2019,Z2019⟩,⟨Z2897,(R Z6839 u34 34),Z2897,Z2897⟩⟩,⟨⟨(R Z403 u88 88),Z3813,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z4914,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u108 Z2178 108),(R Z5669 u100 100),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3096 u44 44),Z7018,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4084 u100 100),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1494,Z5054,Z1494,Z1494⟩,⟨Z2380,Z5825,Z2380,Z2380⟩,⟨(R u63 Z3233 63),Z7393,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4524,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R Z5210 u84 84),Z1765,Z1765⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),(R Z6547 u34 34),(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,⟨Z3417,(R Z7589 u34 34),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R Z7646 u34 34),(R u65 Z25 65)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4640,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1828,(R (R Z5248 u84 84) u100 100),Z1828,Z1828⟩,⟨(R u38 Z2765 38),Z6727,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u86 Z281 86),Z3683,Z7796,(R u86 Z281 86)⟩,⟨Z1141,Z4812,Z1141,Z1141⟩,⟨(R u112 Z2065 112),Z5485,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2956 113),Z6871,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z474,Z3861,Z474,Z474⟩,⟨Z1356,Z4965,Z1356,Z1356⟩,⟨(R u112 (R u108 Z2275 108) 112),Z5726,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u63 Z3140 63),Z7124,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,Z4188,Z671,Z671⟩,⟨(R u86 Z1535 86),Z5099,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2515 49),Z5883,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,Z7472,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3547,(R Z7689 u34 34),(R u65 Z118 65)⟩,⟨Z961,Z4704,Z961,Z961⟩,⟨(R u38 Z1927 38),(R (R Z5269 u84 84) u100 100),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u63 Z2826 63),(R Z6793 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3718,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1190,(R Z4860 u100 100),Z1190,Z1190⟩,⟨Z2116,Z5606,Z2116,Z2116⟩,⟨(R u90 Z3001 90),(R Z6948 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z531 15),Z3883,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1400,Z5004,Z1400,Z1400⟩,⟨Z2328,Z5752,Z2328,Z2328⟩,⟨Z3195,Z7170,Z3195,Z3195⟩⟩,⟨⟨Z704,(R Z4332 u100 100),Z704,Z704⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5140,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),Z6087,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7511 u88 88),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨Z162,Z3598,(R Z7735 u34 34),Z162⟩,⟨Z989,Z4748,Z989,Z989⟩,⟨Z1996,(R Z5296 u84 84),Z1996,Z1996⟩,⟨Z2875,Z6821,Z2875,Z2875⟩⟩,⟨⟨Z378,Z3765,Z378,Z378⟩,⟨(R u90 Z1265 90),Z4892,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2164 108),Z5645,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3061 127),Z6989,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4024,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1439,Z5033,Z1439,Z1439⟩,⟨Z2355,(R Z5780 u100 100),Z2355,Z2355⟩,⟨Z3218,Z7349,Z3218,Z3218⟩⟩,⟨⟨Z722,Z4464,Z722,Z722⟩,⟨(R Z1656 u88 88),Z5173,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2665,(R Z6454 u34 34),Z2665,Z2665⟩,⟨Z3372,(R Z7542 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3649,(R Z7755 u34 34),(R u65 Z225 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z4773 u84 84),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R Z2027 u111 111),(R Z5444 u100 100),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2907 u88 88),(R Z6844 u34 34),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z411 1),Z3826,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1324 90),(R Z4922 u84 84),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2189,Z5692,Z2189,Z2189⟩,⟨Z3106,(R Z7058 u34 34),Z3106,Z3106⟩⟩,⟨⟨Z612,Z4104,Z612,Z612⟩,⟨Z1499,(R Z5060 u84 84),Z1499,Z1499⟩,⟨(R u112 Z2387 112),Z5837,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u63 Z3238 63),(R Z7407 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4544,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1786,(R Z5215 u84 84),Z1786,Z1786⟩,⟨(R u49 Z2707 49),(R Z6561 u34 34),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3433,(R Z7594 u34 34),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3506,(R Z7651 u34 34),(R u65 Z32 65)⟩,⟨(R u79 Z792 79),Z4656,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1871,(R Z5253 u84 84),Z1871,Z1871⟩,⟨Z2781,(R Z6738 u34 34),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z302 15),Z3689,Z7802,(R u15 Z302 15)⟩,⟨Z1154,Z4838,Z1154,Z1154⟩,⟨Z2083,Z5492,Z2083,Z2083⟩,⟨Z2966,Z6882,Z2966,Z2966⟩⟩,⟨⟨Z486,Z3866,Z486,Z486⟩,⟨Z1369,Z4983,Z1369,Z1369⟩,⟨(R u108 (R Z2292 u100 100) 108),Z5732,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u127 Z3154 127),(R Z7130 u34 34),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z688,(R Z4212 u84 84),Z688,Z688⟩,⟨(R u90 Z1539 90),(R Z5117 u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2532 113),Z5911,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),(R (R Z7491 u34 34) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3557,(R Z7694 u34 34),(R u65 Z129 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z4732,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u38 Z1934 38),(R (R Z5274 u84 84) u100 100),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2841 127),(R Z6797 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z356,Z3724,Z356,Z356⟩,⟨Z1200,(R Z4865 u100 100),Z1200,Z1200⟩,⟨Z2131,(R Z5612 u100 100),Z2131,Z2131⟩,⟨(R Z3012 u114 114),(R Z6955 u88 88),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u79 Z545 79),Z3930,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1404,Z5010,Z1404,Z1404⟩,⟨Z2338,(R Z5765 u100 100),Z2338,Z2338⟩,⟨Z3200,(R Z7309 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z708,Z4352,Z708,Z708⟩,⟨Z1606,Z5146,Z1606,Z1606⟩,⟨(R u113 Z2624 113),Z6163,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3320,(R Z7518 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z172,Z3613,(R Z7740 u34 34),Z172⟩,⟨Z1037,Z4753,Z1037,Z1037⟩,⟨Z2004,(R Z5301 u84 84),Z2004,Z2004⟩,⟨Z2882,Z6827,Z2882,Z2882⟩⟩,⟨⟨Z386,Z3773,Z386,Z386⟩,⟨Z1273,Z4902,Z1273,Z1273⟩,⟨Z2169,Z5656,Z2169,Z2169⟩,⟨Z3071,(R Z6995 u34 34),Z3071,Z3071⟩⟩,⟨⟨(R Z591 u44 44),Z4044,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1453,Z5039,Z1453,Z1453⟩,⟨(R u38 Z2365 38),(R Z5787 u100 100),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3223,(R Z7356 u34 34),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z728 15),Z4484,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5180,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2669,Z6507,Z2669,Z2669⟩,⟨Z3393,(R Z7555 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3656,(R Z7763 u34 34),(R u65 Z233 65)⟩,⟨(R u86 Z1111 86),(R Z4778 u84 84),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u38 Z2031 38),(R Z5454 u100 100),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R Z2911 u88 88),Z6848,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z4927 u84 84) u100 100),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z2212 u44 44),Z5700,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3113 108),(R Z7084 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4124 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1510,(R Z5065 u84 84),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5845,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7424 u34 34),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4564 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1791,(R Z5220 u84 84),Z1791,Z1791⟩,⟨(R u113 Z2727 113),(R Z6567 u34 34),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3439,Z7621,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3456,Z7639,(R u1 Z6 1)⟩,⟨(R u15 Z761 15),(R Z4580 u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1812 u100 100),(R Z5240 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2739 113),Z6691,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z247,Z3671,(R Z7768 u34 34),Z247⟩,⟨(R u86 Z1122 86),Z4801,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2040,Z5461,Z2040,Z2040⟩,⟨(R u113 Z2940 113),Z6860,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3845,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1333 90),(R Z4934 u84 84),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 Z2219 108),(R Z5710 u100 100),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3119,(R Z7091 u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z648 79),(R Z4152 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1527 90),(R Z5071 u84 84),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u112 (R u108 Z2493 108) 112),Z5855,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨(R u127 Z3253 127),(R Z7446 u34 34),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z88,Z3522,Z7682,Z88⟩,⟨(R u49 (R u1 Z831 1) 49),Z4676,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1912,(R Z5260 u84 84),Z1912,Z1912⟩,⟨Z2806,Z6768,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z328 79),Z3703,Z7821,(R u79 Z328 79)⟩,⟨(R Z1177 u88 88),Z4851,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2104,Z5507,Z2104,Z2104⟩,⟨(R Z2989 u26 26),Z6898,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z497 90),Z3876,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1388,Z4990,Z1388,Z1388⟩,⟨Z2313,Z5738,Z2313,Z2313⟩,⟨(R u127 Z3166 127),(R Z7136 u34 34),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z693,(R Z4236 u84 84),Z693,Z693⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5128 u100 100),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2542 49),(R Z5974 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7503 u88 88),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨Z148,Z3575,Z7715,Z148⟩,⟨Z976,Z4739,Z976,Z976⟩,⟨(R u38 (R Z1945 u34 34) 38),(R Z5287 u84 84),(R u38 (R Z1945 u34 34) 38),(R u38 (R Z1945 u34 34) 38)⟩,⟨(R u127 Z2852 127),(R Z6805 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z369,Z3739,Z369,Z369⟩,⟨(R Z1208 u22 22),Z4880,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2142,Z5630,Z2142,Z2142⟩,⟨(R u63 Z3037 63),(R Z6972 u34 34),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z3984 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1421 90),(R Z5016 u100 100),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2343 u111 111),(R Z5771 u100 100),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3210,Z7332,Z3210,Z3210⟩⟩,⟨⟨Z713,Z4428,Z713,Z713⟩,⟨Z1629,(R Z5154 u100 100),Z1629,Z1629⟩,⟨(R u113 Z2636 113),Z6347,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3327,(R (R Z7523 u34 34) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z3618,(R Z7746 u34 34),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨(R u86 Z1051 86),Z4762,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2013,(R Z5310 u84 84),Z2013,Z2013⟩,⟨Z2888,Z6835,Z2888,Z2888⟩⟩,⟨⟨(R Z400 u88 88),Z3799,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z4910,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u108 Z2175 108),(R Z5665 u100 100),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3092 u44 44),Z7005,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z602,Z4072,Z602,Z602⟩,⟨Z1491,Z5048,Z1491,Z1491⟩,⟨(R u112 Z2375 112),Z5821,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3228,Z7367,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z735 15),Z4508,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5191,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2695 u84 84) u114 114),(R Z6541 u34 34),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3412,(R Z7578 u34 34),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3464,(R Z7643 u34 34),(R u1 Z14 1)⟩,⟨(R u79 Z785 79),Z4624,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1817,(R Z5245 u84 84),Z1817,Z1817⟩,⟨Z2750,Z6719,Z2750,Z2750⟩⟩,⟨⟨(R Z268 u22 22),Z3679,Z7778,(R Z268 u22 22)⟩,⟨Z1132,Z4807,Z1132,Z1132⟩,⟨Z2049,(R Z5470 u100 100),Z2049,Z2049⟩,⟨(R u113 Z2952 113),Z6867,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z455,Z3858,Z455,Z455⟩,⟨Z1343,(R Z4956 u100 100),Z1343,Z1343⟩,⟨(R Z2241 u111 111),(R Z5715 u100 100),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3127 63),(R Z7108 u34 34),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4172,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1532 90),(R Z5092 u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u112 (R Z2504 u111 111) 112),Z5866,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨(R u127 Z3259 127),(R Z7451 u34 34),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3539,Z7686,(R u65 Z115 65)⟩,⟨Z940,Z4700,Z940,Z940⟩,⟨(R Z1922 u102 102),(R Z5265 u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2815 63),Z6778,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3710,Z7849,(R u79 Z340 79)⟩,⟨Z1187,Z4856,Z1187,Z1187⟩,⟨Z2109,Z5601,Z2109,Z2109⟩,⟨(R u90 Z2995 90),Z6929,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z512,Z3880,Z512,Z512⟩,⟨Z1393,Z5000,Z1393,Z1393⟩,⟨Z2321,Z5744,Z2321,Z2321⟩,⟨Z3184,Z7155,Z3184,Z3184⟩⟩,⟨⟨Z697,Z4320,Z697,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5136,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),(R Z6061 u34 34),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3297 127),(R Z7508 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z159,Z3591,Z7730,Z159⟩,⟨Z980,Z4744,Z980,Z980⟩,⟨Z1978,(R Z5292 u84 84),Z1978,Z1978⟩,⟨Z2870,Z6818,Z2870,Z2870⟩⟩,⟨⟨Z375,Z3749,Z375,Z375⟩,⟨(R Z1260 u26 26),Z4887,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2157 u34 34) u44 44),Z5640,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u127 Z3051 127),(R Z6982 u34 34),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z576,Z4008,Z576,Z576⟩,⟨(R u90 Z1432 90),Z5029,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2348,(R Z5776 u100 100),Z2348,Z2348⟩,⟨Z3215,Z7344,Z3215,Z3215⟩⟩,⟨⟨Z719,Z4448,Z719,Z719⟩,⟨(R Z1653 u88 88),Z5166,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2656,(R Z6375 u88 88),Z2656,Z2656⟩,⟨Z3353,(R (R Z7528 u34 34) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3644,(R Z7751 u34 34),(R u1 Z211 1)⟩,⟨(R u86 Z1058 86),(R Z4769 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2022,Z5432,Z2022,Z2022⟩,⟨Z2899,(R Z6840 u34 34),Z2899,Z2899⟩⟩,⟨⟨(R Z404 u88 88),Z3814,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1321 90),Z4918,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2179,(R Z5670 u100 100),Z2179,Z2179⟩,⟨(R Z3097 u44 44),Z7020,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 Z609 108),Z4092,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1495,Z5055,Z1495,Z1495⟩,⟨Z2381,Z5826,Z2381,Z2381⟩,⟨(R u63 Z3234 63),Z7396,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4528,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1770,(R Z5211 u84 84),Z1770,Z1770⟩,⟨Z2700,(R Z6555 u34 34),Z2700,Z2700⟩,⟨Z3418,(R Z7590 u34 34),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3500,(R Z7648 u34 34),(R u65 Z27 65)⟩,⟨(R u79 Z789 79),Z4644,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1837,(R Z5250 u84 84),Z1837,Z1837⟩,⟨(R u38 Z2767 38),Z6732,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u86 Z287 86),Z3684,Z7797,(R u86 Z287 86)⟩,⟨Z1150,Z4827,Z1150,Z1150⟩,⟨Z2066,Z5486,Z2066,Z2066⟩,⟨(R u113 Z2958 113),Z6878,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3862,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1362,Z4979,Z1362,Z1362⟩,⟨(R u112 (R u108 Z2280 108) 112),Z5729,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨(R u127 Z3151 127),Z7125,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z677,(R Z4196 u84 84),Z677,Z677⟩,⟨Z1536,Z5100,Z1536,Z1536⟩,⟨(R u49 Z2524 49),Z5895,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),Z7484,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3548,(R Z7690 u34 34),(R u65 Z126 65)⟩,⟨Z962,Z4708,Z962,Z962⟩,⟨(R u38 Z1928 38),(R (R Z5270 u84 84) u100 100),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2834 127),(R Z6794 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3719,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1191,(R Z4861 u100 100),Z1191,Z1191⟩,⟨Z2119,Z5607,Z2119,Z2119⟩,⟨(R u90 Z3004 90),(R (R Z6949 u34 34) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z539 79),Z3884,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1401,Z5005,Z1401,Z1401⟩,⟨Z2329,(R Z5761 u100 100),Z2329,Z2329⟩,⟨Z3196,(R Z7297 u34 34),Z3196,Z3196⟩⟩,⟨⟨Z705,Z4340,Z705,Z705⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5141,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2621 113),(R Z6130 u34 34),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3317,(R (R Z7512 u34 34) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z163,Z3601,(R Z7737 u34 34),Z163⟩,⟨Z990,Z4749,Z990,Z990⟩,⟨Z1998,(R Z5297 u84 84),Z1998,Z1998⟩,⟨Z2878,Z6822,Z2878,Z2878⟩⟩,⟨⟨Z379,Z3767,Z379,Z379⟩,⟨(R u90 Z1267 90),Z4893,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2165 108),Z5650,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3062 127),(R Z6992 u34 34),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4028,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1445 u84 84),Z5034,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u38 Z2356 38),(R Z5781 u100 100),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3220,Z7350,Z3220,Z3220⟩⟩,⟨⟨Z723,Z4468,Z723,Z723⟩,⟨(R Z1657 u88 88),Z5175,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2666,(R Z6455 u34 34),Z2666,Z2666⟩,⟨Z3373,(R Z7545 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3651,(R Z7756 u34 34),(R u65 Z226 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z4774 u84 84) u100 100),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R Z2028 u111 111),Z5447,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2908 u88 88),(R Z6845 u34 34),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u1 Z414 1),Z3827,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z4924 u84 84),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2205,Z5693,Z2205,Z2205⟩,⟨(R u108 Z3107 108),Z7064,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z618,Z4112,Z618,Z618⟩,⟨Z1500,(R Z5061 u84 84),Z1500,Z1500⟩,⟨(R u112 Z2390 112),Z5838,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u63 Z3239 63),(R Z7409 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4548,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1787,(R Z5216 u84 84),Z1787,Z1787⟩,⟨(R u49 Z2712 49),(R Z6562 u34 34),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3434,(R Z7595 u34 34),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3510,Z7660,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4661,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u38 Z1873 38),(R Z5255 u84 84),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u86 Z2783 86),Z6741,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u15 Z305 15),Z3690,Z7804,(R u15 Z305 15)⟩,⟨Z1167,(R Z4839 u100 100),Z1167,Z1167⟩,⟨Z2084,Z5493,Z2084,Z2084⟩,⟨Z2968,(R Z6887 u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u90 Z488 90),Z3868,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1375,Z4984,Z1375,Z1375⟩,⟨Z2295,Z5733,Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R Z7131 u34 34),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,(R (R Z4216 u84 84) u100 100),Z689,Z689⟩,⟨(R u86 Z1540 86),Z5120,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2534 113),(R Z5915 u34 34),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3271 63),(R Z7497 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3559,(R Z7695 u34 34),(R u65 Z130 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z4733,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u38 Z1938 38),(R (R Z5275 u84 84) u100 100),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2846 127),(R Z6800 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z357,Z3733,Z357,Z357⟩,⟨Z1201,(R Z4866 u100 100),Z1201,Z1201⟩,⟨Z2133,(R Z5614 u100 100),Z2133,Z2133⟩,⟨Z3018,(R Z6956 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),(R Z3934 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1411,Z5011,Z1411,Z1411⟩,⟨Z2339,(R Z5766 u100 100),Z2339,Z2339⟩,⟨Z3201,(R (R Z7310 u34 34) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z709,Z4360,Z709,Z709⟩,⟨Z1617,(R Z5149 u100 100),Z1617,Z1617⟩,⟨(R u113 Z2632 113),(R Z6254 u34 34),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3323,(R Z7519 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3614,(R Z7741 u34 34),(R (R Z188 u66 66) u84 84)⟩,⟨(R Z1044 u22 22),Z4756,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2006,(R Z5302 u84 84),Z2006,Z2006⟩,⟨Z2883,Z6828,Z2883,Z2883⟩⟩,⟨⟨Z390,Z3774,Z390,Z390⟩,⟨Z1277,Z4903,Z1277,Z1277⟩,⟨Z2171,Z5657,Z2171,Z2171⟩,⟨Z3073,(R Z6997 u34 34),Z3073,Z3073⟩⟩,⟨⟨Z593,Z4048,Z593,Z593⟩,⟨Z1454,Z5040,Z1454,Z1454⟩,⟨(R u38 Z2366 38),(R Z5788 u100 100),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3224,(R Z7358 u34 34),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z730 15),Z4488,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5182,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2670,(R Z6534 u34 34),Z2670,Z2670⟩,⟨Z3394,(R Z7556 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3658,(R Z7764 u34 34),(R u65 Z237 65)⟩,⟨(R u86 Z1112 86),(R Z4779 u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u38 Z2033 38),Z5456,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2912,Z6849,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),Z3831,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z4929 u84 84),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R Z2214 u44 44),Z5701,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3114 108),(R (R Z7085 u34 34) u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4132,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1516,(R Z5066 u84 84),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5846,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R Z7434 u34 34),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4568 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1808,(R Z5221 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2731 113),Z6622,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3451,Z7627,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3458,Z7640,(R u1 Z8 1)⟩,⟨(R u15 Z763 15),(R Z4584 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1813 u100 100),(R Z5241 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2743 113),Z6695,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3672,Z7769,(R u38 Z256 38)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4802,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u38 Z2042 38),Z5462,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u113 Z2943 113),Z6863,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3847,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z4935 u84 84),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u108 Z2223 108),(R Z5711 u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3124,(R Z7092 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z656 79),Z4160,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1528 86),(R Z5072 u84 84),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u112 Z2495 112),Z5856,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R u127 Z3254 127),(R Z7447 u34 34),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,Z7683,(R u1 Z91 1)⟩,⟨Z917,Z4684,Z917,Z917⟩,⟨(R Z1918 u102 102),(R Z5261 u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2808 63),(R Z6769 u34 34),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3704,Z7830,(R u79 Z331 79)⟩,⟨(R Z1179 u88 88),Z4852,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2105,Z5508,Z2105,Z2105⟩,⟨(R Z2990 u26 26),Z6920,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u90 Z501 90),Z3877,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1389,Z4991,Z1389,Z1389⟩,⟨Z2316,Z5740,Z2316,Z2316⟩,⟨Z3175,Z7141,Z3175,Z3175⟩⟩,⟨⟨Z694,(R Z4244 u84 84),Z694,Z694⟩,⟨(R u90 Z1545 90),Z5131,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2543 49),Z5982,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3294 127),(R Z7504 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z149,Z3578,Z7716,Z149⟩,⟨Z977,Z4740,Z977,Z977⟩,⟨(R u38 (R Z1946 u34 34) 38),(R Z5289 u84 84),(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,⟨Z2855,(R Z6808 u34 34),Z2855,Z2855⟩⟩,⟨⟨Z370,Z3741,Z370,Z370⟩,⟨Z1235,Z4883,Z1235,Z1235⟩,⟨Z2143,Z5635,Z2143,Z2143⟩,⟨(R u127 Z3045 127),Z6975,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z562,Z3992,Z562,Z562⟩,⟨(R u90 Z1423 90),(R Z5018 u100 100),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2344 u111 111),(R Z5772 u100 100),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3211,(R Z7333 u34 34),Z3211,Z3211⟩⟩,⟨⟨Z715,(R Z4432 u100 100),Z715,Z715⟩,⟨Z1630,(R Z5155 u100 100),Z1630,Z1630⟩,⟨Z2645,(R Z6354 u88 88),Z2645,Z2645⟩,⟨Z3328,(R (R Z7524 u34 34) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z194,Z3619,(R Z7747 u34 34),Z194⟩,⟨(R u86 Z1052 86),Z4763,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2015,(R Z5311 u84 84),Z2015,Z2015⟩,⟨Z2891,Z6836,Z2891,Z2891⟩⟩,⟨⟨Z401,Z3810,Z401,Z401⟩,⟨(R u90 Z1317 90),(R Z4911 u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2176 108),(R Z5666 u100 100),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3094 u44 44),Z7009,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z604 108),Z4076,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1492,Z5049,Z1492,Z1492⟩,⟨(R u112 Z2377 112),Z5822,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3229,Z7374,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z737 15),Z4512,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),Z5192,(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),(R Z6542 u34 34),(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨Z3413,Z7586,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,(R Z7644 u34 34),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),Z4628,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1824,(R Z5246 u84 84),Z1824,Z1824⟩,⟨Z2753,Z6720,Z2753,Z2753⟩⟩,⟨⟨Z275,Z3680,Z7784,Z275⟩,⟨Z1133,Z4810,Z1133,Z1133⟩,⟨(R Z2055 u48 48),(R Z5472 u100 100),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u113 Z2953 113),Z6868,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z459,Z3859,Z459,Z459⟩,⟨Z1344,Z4959,Z1344,Z1344⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z5716 u100 100),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R u63 Z3128 63),Z7115,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4180,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1533 90),Z5095,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2511 49),Z5867,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),(R Z7452 u34 34),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3542,Z7687,(R u65 Z116 65)⟩,⟨Z941,Z4701,Z941,Z941⟩,⟨Z1923,(R Z5266 u84 84),Z1923,Z1923⟩,⟨(R u63 Z2820 63),(R Z6779 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3715,Z7850,(R u79 Z341 79)⟩,⟨Z1188,Z4857,Z1188,Z1188⟩,⟨Z2110,Z5603,Z2110,Z2110⟩,⟨Z2997,(R Z6936 u34 34),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z518 15),Z3881,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1394,Z5001,Z1394,Z1394⟩,⟨Z2326,Z5750,Z2326,Z2326⟩,⟨Z3190,Z7156,Z3190,Z3190⟩⟩,⟨⟨Z702,Z4324,Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5137,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6062 u34 34),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7509 u88 88),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨Z160,Z3595,(R Z7733 u34 34),Z160⟩,⟨Z987,Z4745,Z987,Z987⟩,⟨Z1983,(R Z5293 u84 84),Z1983,Z1983⟩,⟨Z2871,(R Z6819 u34 34),Z2871,Z2871⟩⟩,⟨⟨Z376,Z3756,Z376,Z376⟩,⟨(R u90 Z1262 90),Z4888,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2162 u34 34) u44 44),Z5642,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R u127 Z3056 127),Z6985,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z579,(R Z4012 u100 100),Z579,Z579⟩,⟨(R u90 Z1433 90),Z5030,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u38 Z2353 38),(R Z5777 u100 100),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3216,Z7345,Z3216,Z3216⟩⟩,⟨⟨Z720,Z4452,Z720,Z720⟩,⟨(R Z1654 u88 88),Z5169,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2662,(R Z6410 u34 34),Z2662,Z2662⟩,⟨Z3357,(R (R Z7529 u34 34) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3645,(R Z7752 u34 34),(R u1 Z213 1)⟩,⟨Z1063,(R Z4771 u84 84),Z1063,Z1063⟩,⟨(R Z2024 u111 111),Z5436,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2902,(R Z6841 u34 34),Z2902,Z2902⟩⟩,⟨⟨(R Z405 u88 88),Z3817,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z4919,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2180,(R Z5671 u100 100),Z2180,Z2180⟩,⟨(R u108 Z3100 108),Z7031,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 Z610 108),Z4096,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1496,Z5056,Z1496,Z1496⟩,⟨Z2384,Z5827,Z2384,Z2384⟩,⟨(R u63 Z3235 63),(R Z7399 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4532,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1771,(R (R Z5212 u84 84) u100 100),Z1771,Z1771⟩,⟨(R u49 Z2701 49),(R Z6558 u34 34),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3420,(R Z7591 u34 34),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3501,(R Z7649 u34 34),(R u65 Z28 65)⟩,⟨(R u79 Z790 79),Z4648,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1843 u44 44),(R Z5251 u84 84),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u38 Z2770 38),(R Z6734 u88 88),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z3686,Z7799,(R (R Z295 u66 66) u102 102)⟩,⟨Z1151,(R Z4828 u100 100),Z1151,Z1151⟩,⟨(R u112 Z2076 112),Z5488,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2961,Z6879,Z2961,Z2961⟩⟩,⟨⟨(R Z483 u26 26),Z3863,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1364,Z4980,Z1364,Z1364⟩,⟨(R u112 (R u108 Z2281 108) 112),Z5730,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨(R u127 Z3152 127),(R Z7128 u34 34),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z681,(R Z4204 u84 84),Z681,Z681⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5101,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2530 113),Z5903,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),(R Z7489 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3553,(R Z7691 u34 34),(R u65 Z127 65)⟩,⟨Z963,Z4724,Z963,Z963⟩,⟨(R u38 Z1932 38),(R (R Z5271 u84 84) u100 100),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2837 127),(R Z6795 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z349,Z3721,Z349,Z349⟩,⟨Z1192,(R Z4862 u100 100),Z1192,Z1192⟩,⟨Z2128,(R Z5610 u100 100),Z2128,Z2128⟩,⟨(R u90 Z3007 90),(R Z6951 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z543 79),Z3885,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1402,Z5007,Z1402,Z1402⟩,⟨Z2330,(R Z5762 u100 100),Z2330,Z2330⟩,⟨Z3197,Z7306,Z3197,Z3197⟩⟩,⟨⟨Z706,Z4344,Z706,Z706⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5142,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2622 113),(R Z6131 u34 34),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3318,(R Z7515 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z164,Z3602,(R Z7738 u34 34),Z164⟩,⟨Z995,Z4750,Z995,Z995⟩,⟨Z2001,(R Z5298 u84 84),Z2001,Z2001⟩,⟨Z2880,Z6825,Z2880,Z2880⟩⟩,⟨⟨Z380,Z3769,Z380,Z380⟩,⟨(R u90 Z1268 90),Z4896,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2166 108),(R Z5653 u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3063 127),(R Z6993 u34 34),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4032,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1447,Z5035,Z1447,Z1447⟩,⟨(R u38 Z2357 38),(R Z5782 u100 100),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3221,(R Z7354 u34 34),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z726 15),Z4472,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1659,Z5177,Z1659,Z1659⟩,⟨Z2667,(R Z6494 u34 34),Z2667,Z2667⟩,⟨Z3376,(R Z7550 u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3652,(R Z7757 u34 34),(R u65 Z227 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z4776 u84 84),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R Z2029 u111 111),Z5451,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2909 u88 88),(R Z6846 u34 34),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u1 Z415 1),Z3828,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1326 90),(R Z4925 u84 84),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2210 u44 44),Z5697,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u108 Z3109 108),(R Z7072 u34 34),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4116,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,(R Z5062 u84 84),Z1503,Z1503⟩,⟨Z2393,Z5840,Z2393,Z2393⟩,⟨(R u63 Z3241 63),(R Z7410 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4552,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1788,(R Z5217 u84 84),Z1788,Z1788⟩,⟨(R u49 Z2713 49),(R Z6563 u34 34),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3436,(R Z7596 u34 34),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3517,Z7663,(R u1 Z36 1)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4664,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1887,(R Z5256 u84 84),Z1887,Z1887⟩,⟨(R u86 Z2788 86),Z6744,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u15 Z308 15),Z3691,Z7812,(R u15 Z308 15)⟩,⟨Z1171,Z4843,Z1171,Z1171⟩,⟨Z2089,Z5496,Z2089,Z2089⟩,⟨Z2977,(R Z6891 u34 34),Z2977,Z2977⟩⟩,⟨⟨(R u90 Z491 90),Z3873,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1376,Z4986,Z1376,Z1376⟩,⟨Z2300,Z5735,Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R Z7133 u34 34),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z690,(R Z4224 u84 84),Z690,Z690⟩,⟨(R u86 Z1541 86),Z5121,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2535 113),Z5923,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),(R Z7500 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z139,Z3560,(R Z7696 u34 34),Z139⟩,⟨(R (R Z967 u81 81) u84 84),(R Z4734 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u38 Z1939 38),(R (R Z5276 u84 84) u100 100),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2847 127),(R Z6802 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z359,Z3735,Z359,Z359⟩,⟨Z1202,(R Z4867 u100 100),Z1202,Z1202⟩,⟨Z2134,(R Z5615 u100 100),Z2134,Z2134⟩,⟨(R u63 Z3024 63),(R Z6957 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),Z3962,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1412,(R Z5013 u100 100),Z1412,Z1412⟩,⟨Z2340,(R Z5767 u100 100),Z2340,Z2340⟩,⟨Z3203,(R Z7311 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z710,Z4364,Z710,Z710⟩,⟨Z1623,(R Z5150 u100 100),Z1623,Z1623⟩,⟨(R u113 Z2633 113),(R Z6255 u34 34),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3324,(R Z7520 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3615,(R Z7742 u34 34),(R (R Z189 u66 66) u100 100)⟩,⟨(R Z1045 u22 22),Z4757,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2007,(R Z5304 u84 84),Z2007,Z2007⟩,⟨Z2884,(R Z6829 u34 34),Z2884,Z2884⟩⟩,⟨⟨Z392,Z3793,Z392,Z392⟩,⟨Z1280,(R Z4904 u84 84),Z1280,Z1280⟩,⟨Z2172,Z5660,Z2172,Z2172⟩,⟨Z3075,(R Z6998 u34 34),Z3075,Z3075⟩⟩,⟨⟨(R u108 Z595 108),Z4052,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1464,Z5041,Z1464,Z1464⟩,⟨Z2367,Z5817,Z2367,Z2367⟩,⟨Z3225,(R Z7359 u34 34),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z731 15),Z4492,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5184,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2671,(R Z6535 u34 34),Z2671,Z2671⟩,⟨Z3395,(R Z7562 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3660,(R Z7765 u34 34),(R u65 Z238 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z4781 u84 84),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u38 Z2034 38),Z5457,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u49 Z2920 49),Z6850,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3832,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1330 90),(R Z4930 u84 84),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2215,Z5706,Z2215,Z2215⟩,⟨Z3115,(R Z7087 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z645 79),Z4140,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5067 u84 84),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5850,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),Z7440,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4572 u100 100),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1809,(R Z5236 u84 84),Z1809,Z1809⟩,⟨(R u113 Z2732 113),Z6639,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3452,Z7628,Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41749 ok41749)
