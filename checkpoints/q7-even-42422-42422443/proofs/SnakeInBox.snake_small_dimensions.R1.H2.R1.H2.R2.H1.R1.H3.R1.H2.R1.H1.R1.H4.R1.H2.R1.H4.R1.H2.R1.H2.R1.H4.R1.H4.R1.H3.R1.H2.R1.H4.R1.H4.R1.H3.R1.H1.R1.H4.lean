import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s26390 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178869) (lf 57349) (lf 57349)) (node (lf 12282290311) (lf 981902379597906006) (lf 12282290311) (lf 12282290311)) (node (lf 44535523139655) (lf 109963242897460) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147447) (lf 129753513033766) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885804043) (lf 119857706909712) (lf 2885804043) (lf 2885804043)) (node (lf 33538661834773) (lf 102258876825616) (lf 33538661834773) (lf 33538661834773)) (node (lf 1843353) (lf 112163608428608) (lf 1843353) (lf 1843353)) (node (lf 1007735) (lf 6936804531906789441586) (lf 1007735) (lf 1007735))) (node (node (lf 15944596496389) (lf 98966985670702) (lf 15944596496389) (lf 15944596496389)) (node (lf 67623924949035) (lf 900822190256504856) (lf 67623924949035) (lf 67623924949035)) (node (lf 876579) (lf 14966423564) (lf 876579) (lf 876579)) (lf 3375385)) (node (node (lf 33537051025429) (lf 1116999922186387510) (lf 33537051025429) (lf 33537051025429)) (node (lf 127007486189767) (lf 1134992876326354972) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772246187) (lf 76974940848136) (lf 15772246187) (lf 15772246187)) (lf 3260741))) (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 10994736874783047434250) (lf 1135043456478969976) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092016033906830) (lf 8043699249423435006004) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926621122665) (lf 11946328114) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 15944059559941) (lf 878304192119652376) (lf 15944059559941) (lf 15944059559941)) (node (lf 31339772796967) (lf 138551887888400) (lf 31339772796967) (lf 31339772796967)) (node (lf 14698504347) (lf 1135024762163740736) (lf 14698504347) (lf 14698504347)) (node (lf 2105473) (lf 103361878196284) (lf 2105473) (lf 2105473))) (node (node (lf 10268893331) (lf 117660831105070) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311931) (lf 1117002668952191000) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 12819185706) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 270351) (lf 1135009371618508858) (lf 270351) (lf 270351)) (node (lf 14027399305) (lf 1008905279020367918) (lf 14027399305) (lf 14027399305)) (node (lf 909419) (lf 9395404812) (lf 909419) (lf 909419)) (lf 3359055))) (node (node (node (lf 1543577607) (lf 100066497421366) (lf 1543577607) (lf 1543577607)) (node (lf 11142328850567594852390) (lf 810733698323546128) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 123709085556937) (lf 918834384642506806) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389615675) (lf 129754989428796) (lf 8389615675) (lf 8389615675))) (node (node (lf 3154239495) (lf 1008895936929988632) (lf 3154239495) (lf 3154239495)) (node (lf 9076653869361651925158) (lf 702645109048705048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980385997) (lf 1135024767264325718) (lf 16980385997) (lf 16980385997)) (lf 3195139)) (node (node (lf 10330428896601853558792) (lf 109964250480692) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685058205) (lf 837755296490569756) (lf 12685058205) (lf 12685058205)) (node (lf 6912794663) (lf 13959422032) (lf 6912794663) (lf 6912794663)) (lf 3162419)) (node (node (lf 1269903) (lf 136352529055808) (lf 1269903) (lf 1269903)) (node (lf 129206509478091) (lf 119852807749678) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657385143260479568) (lf 7674674273965792755724) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3359067))) (node (node (node (lf 13745036271623) (lf 98966985670672) (lf 13745036271623) (lf 13745036271623)) (node (lf 100617462112403) (lf 138546786975760) (lf 100617462112403) (lf 100617462112403)) (node (lf 12618104422856248672278) (lf 9298276005921082507318) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926889558125) (lf 129755928952906) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10035389081661512712200) (lf 89620667170844) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 11511308765289750364184) (lf 6715425574329711493144) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1827023) (lf 1826879) (lf 1827023) (lf 1827023)) (lf 3326217)) (node (node (lf 3959644171) (lf 1135014320561684532) (lf 3959644171) (lf 3959644171)) (node (lf 565315) (lf 9297969746852769595420) (lf 565315) (lf 565315)) (node (lf 16712016101) (lf 108858027065412) (lf 16712016101) (lf 16712016101)) (lf 3506491)) (node (node (lf 6510092321) (lf 138551888470140) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710733) (lf 1117012562409111598) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867123) (lf 12348489748) (lf 68727597867123) (lf 68727597867123)) (lf 3342691)))) (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 1368201) (lf 1117010368419266646) (lf 1368201) (lf 1368201)) (node (lf 100949364644900102929465358) (lf 981883680853590068) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986667575) (lf 103365502009386) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403029131) (lf 123158389325840) (lf 10403029131) (lf 10403029131)) (node (lf 64325524332597) (lf 13422297104) (lf 64325524332597) (lf 64325524332597)) (node (lf 16711950537) (lf 123158724870208) (lf 16711950537) (lf 16711950537)) (node (lf 115457138689183988937637950) (lf 7674692312553558081592) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182836929063844724740) (lf 102265520603182) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124557991190806554) (lf 9297996766251510611992) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876163) (lf 76972189958156) (lf 1876163) (lf 1876163)) (lf 3375389)) (node (node (lf 10477894764999764770828) (lf 107214866481210) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 118211393151111) (lf 1135017067730141212) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742797) (lf 93467615510536) (lf 7315742797) (lf 7315742797)) (lf 3211591))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 1548459) (lf 810731499300257808) (lf 1548459) (lf 1548459)) (node (lf 44535523155985) (lf 8265069185507607035956) (lf 44535523155985) (lf 44535523155985)) (node (lf 13872496543863466164280) (lf 111063023042616) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9887797112474035109892) (lf 107212584779800) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 30239992635415) (lf 1117004865827602448) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101288653) (lf 1135043453861691456) (lf 15101288653) (lf 15101288653)) (node (lf 8658067521) (lf 8560226102284798001212) (lf 8658067521) (lf 8658067521))) (node (node (lf 12282159239) (lf 123156241842222) (lf 12282159239) (lf 12282159239)) (node (lf 35738221977629) (lf 8043699234030272217112) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852630117) (lf 14966784056) (lf 7852630117) (lf 7852630117)) (lf 3162411)) (node (node (lf 221199) (lf 112155286831139) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 100059853537326) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 103363488743436) (lf 7449960527) (lf 7449960527)) (lf 3539279))) (node (node (node (lf 4764852231) (lf 117660831105059) (lf 4764852231) (lf 4764852231)) (node (lf 1466419) (lf 918820090991050768) (lf 1466419) (lf 1466419)) (node (lf 123159329751240) (lf 1116992771199598646) (lf 123159329751240) (lf 123159329751240)) (node (lf 16980599027) (lf 13959299140) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706439) (lf 1134996726496591896) (lf 13892706439) (lf 13892706439)) (node (lf 1515577) (lf 8264843990133075312664) (lf 1515577) (lf 1515577)) (node (lf 1679517) (lf 1117015866312949856) (lf 1679517) (lf 1679517)) (lf 3285391)) (node (node (lf 12416393367) (lf 963869287243235380) (lf 12416393367) (lf 12416393367)) (node (lf 532543) (lf 963856087935991836) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 1826898) (lf 16040911047) (lf 16040911047)) (lf 3326259)) (node (node (lf 1564815) (lf 112163609403468) (lf 1564815) (lf 1564815)) (node (lf 129206509461643) (lf 112163608428590) (lf 129206509461643) (lf 129206509461643)) (node (lf 1990771) (lf 846753703544717324) (lf 1990771) (lf 1990771)) (lf 3375457))) (node (node (node (lf 10268778631) (lf 102265520603152) (lf 10268778631) (lf 10268778631)) (node (lf 102816619585683) (lf 918833285130780688) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553853078) (lf 1116994970222854202) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020102025499227619388) (lf 129756331606096) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 3422724115) (lf 918823944650850332) (lf 3422724115) (lf 3422724115)) (node (lf 12416639129) (lf 7600869289869380583448) (lf 12416639129) (lf 12416639129)) (node (lf 1585337444088922144) (lf 122604673466376) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3326221)) (node (node (lf 10537361555) (lf 109963377926198) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 8264961085922410414108) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 1004417079401119814) (lf 1925227) (lf 1925227)) (lf 3326269)) (node (node (lf 1335331) (lf 981896879892283468) (lf 1335331) (lf 1335331)) (node (lf 59928551661581) (lf 6863008549512073887796) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727597867061) (lf 13959299092) (lf 68727597867061) (lf 68727597867061)) (lf 3178861)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 1515657) (lf 1008926176385433690) (lf 1515657) (lf 1515657)) (node (lf 114912858300559) (lf 918844287226576948) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880279) (lf 127554758180906) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624270987) (lf 138551552344080) (lf 13624270987) (lf 13624270987)) (node (lf 11363716799950966136852) (lf 119852807749648) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1117015867253129368) (lf 981896874993221696) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2105535) (lf 101162854940728) (lf 2105535) (lf 2105535))) (node (node (lf 1677910035) (lf 4496818222) (lf 1677910035) (lf 1677910035)) (node (lf 7010609527555859234970) (lf 981868287690801176) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 778260) (lf 1892547) (lf 1892547)) (lf 3522845)) (node (node (lf 10537361549) (lf 927843788759089210) (lf 10537361549) (lf 10537361549)) (node (lf 8486430125394151096454) (lf 8265069172313467502620) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788191944845590604) (lf 9127362568) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3342663))) (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (node (lf 1548429) (lf 109961363521552) (lf 1548429) (lf 1548429)) (node (lf 6510223437) (lf 9150593965840568942644) (lf 6510223437) (lf 6510223437)) (node (lf 17249018089) (lf 129754720993336) (lf 17249018089) (lf 17249018089))) (node (node (lf 918820095354028164) (lf 918823944382414872) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730989123407855638) (lf 1008923970718318608) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2072795) (lf 1117004871196672076) (lf 2072795) (lf 2072795)) (node (lf 1056865) (lf 1062952873937961020) (lf 1056865) (lf 1056865))) (node (node (lf 1253401) (lf 136352529055790) (lf 1253401) (lf 1253401)) (node (lf 11658630518499585720348) (lf 8265069170114444247064) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15839592677) (lf 1564740) (lf 15839592677) (lf 15839592677)) (lf 3309867)) (node (node (lf 516119) (lf 113260637044800) (lf 516119) (lf 516119)) (node (lf 58829979639883) (lf 102258876825646) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 114358605185036) (lf 16040911055) (lf 16040911055)) (lf 3227987))) (node (node (node (lf 10134560903) (lf 136352529055779) (lf 10134560903) (lf 10134560903)) (node (lf 63225475784723) (lf 100059182383120) (lf 63225475784723) (lf 63225475784723)) (node (lf 63227757748243) (lf 1008916279908368438) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846315739) (lf 950340) (lf 16846315739) (lf 16846315739))) (node (node (lf 44531361898505) (lf 810733698323603484) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953558553) (lf 819738698689396760) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826911) (lf 8265105227498765598796) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 828750302635278472) (lf 1008905279020367907) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564859) (lf 1134992876326207516) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 15839256684) (lf 15503777959) (lf 15503777959)) (lf 3506487)) (node (node (lf 2214830097) (lf 119860190797914) (lf 2214830097) (lf 2214830097)) (node (lf 8634058123378647646346) (lf 963882476215304238) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986896979) (lf 7674755338759085572108) (lf 7986896979) (lf 7986896979)) (lf 3490145))) (node (node (node (lf 110511187370117) (lf 13423108112) (lf 110511187370117) (lf 110511187370117)) (node (lf 8929061901273753084066) (lf 1008905279020367888) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1761433) (lf 1008916280176803898) (lf 1761433) (lf 1761433)) (node (lf 16980598973) (lf 15570206824) (lf 16980598973) (lf 16980598973))) (node (node (lf 5570453523) (lf 981874339434151964) (lf 5570453523) (lf 5570453523)) (node (lf 16711622837) (lf 819738699360550936) (lf 16711622837) (lf 16711622837)) (node (lf 2105569) (lf 122604673859592) (lf 2105569) (lf 2105569)) (lf 3490065)) (node (node (lf 12550627475) (lf 927841589735833654) (lf 12550627475) (lf 12550627475)) (node (lf 11953940561512599404548) (lf 7527109337371195686940) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181262891) (lf 111057050419274) (lf 7181262891) (lf 7181262891)) (lf 3440961)) (node (node (lf 1368227) (lf 1008918479804039244) (lf 1368227) (lf 1368227)) (node (lf 14027432139) (lf 9150404814656219037748) (lf 14027432139) (lf 14027432139)) (node (lf 13724936103172250681396) (lf 93469628776486) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1117015863829921888) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 1008916279774150708) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9150697582724241866934) (lf 11945934898) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7453250302387237781643) (lf 878300893584719896) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12349513906) (lf 112163608428560) (lf 12349513906) (lf 12349513906)) (node (lf 12765696389844703002698) (lf 1008919572671742016) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2023663) (lf 936849885348102200) (lf 2023663) (lf 2023663))) (node (node (lf 3691175955) (lf 112161125400622) (lf 3691175955) (lf 3691175955)) (node (lf 9224227823600260169882) (lf 918844285347528728) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 6376013844) (lf 1925283) (lf 1925283)) (lf 3473695)) (node (node (lf 12684861581) (lf 1008908582051905594) (lf 12684861581) (lf 12684861581)) (node (lf 128107132035271) (lf 837768490630152238) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676941) (lf 127552476479496) (lf 15906676941) (lf 15906676941)) (lf 3293515))) (node (node (node (lf 4630683653) (lf 89620667195420) (lf 4630683653) (lf 4630683653)) (node (lf 129754989936780) (lf 1008889885857349648) (lf 129754989936780) (lf 129754989936780)) (node (lf 12396644407632502292496) (lf 900822192269770806) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056315) (lf 111063291478076) (lf 2056315) (lf 2056315))) (node (node (lf 3154255887) (lf 963859940656201752) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669491) (lf 702645107840745496) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980336797) (lf 1135020369217814606) (lf 16980336797) (lf 16980336797)) (node (lf 17249050849) (lf 114354712870980) (lf 17249050849) (lf 17249050849))) (node (node (lf 18143619751945) (lf 98960341893155) (lf 18143619751945) (lf 18143619751945)) (node (lf 139100906021045) (lf 8265123213309972791320) (lf 139100906021045) (lf 139100906021045)) (node (lf 7047274535) (lf 14966898758) (lf 7047274535) (lf 7047274535)) (lf 3440943)) (node (node (lf 1319063) (lf 119859854393408) (lf 1319063) (lf 1319063)) (node (lf 99739700883462732043010058) (lf 1135009369000722478) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449944145) (lf 6936723446222775697420) (lf 7449944145) (lf 7449944145)) (lf 3424599))) (node (node (node (lf 13355901063) (lf 89620666875920) (lf 13355901063) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 112155286683664) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12470512453668770955282) (lf 9150503894947532996662) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846119099) (lf 129755660517446) (lf 16846119099) (lf 16846119099))) (node (node (lf 82209907356971112272592904) (lf 819744752848519196) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 66524816023605) (lf 918817891967942680) (lf 66524816023605) (lf 66524816023605)) (node (lf 778319) (lf 9150593980134220103758) (lf 778319) (lf 778319)) (lf 3211529)) (node (node (lf 3959660571) (lf 1116991671687995444) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 900818891990007836) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121032805) (lf 950367) (lf 8121032805) (lf 8121032805)) (lf 3359035)) (node (node (lf 4362346521) (lf 136352865214584) (lf 4362346521) (lf 4362346521)) (node (lf 59928820162635) (lf 1135019264605519918) (lf 59928820162635) (lf 59928820162635)) (node (lf 7718199347) (lf 936825696092291084) (lf 7718199347) (lf 7718199347)) (lf 3195235))) (node (node (node (lf 1138699) (lf 113260637044752) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 109963377033232) (lf 1482805) (lf 1482805)) (node (lf 14430052505) (lf 9150503897146556252218) (lf 14430052505) (lf 14430052505)) (node (lf 1153060609606910140) (lf 891803990382641190) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 97866870866067) (lf 1116982328255512604) (lf 97866870866067) (lf 97866870866067)) (node (lf 33539064487979) (lf 8264961083723387158552) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 1062924286098661384) (lf 843877) (lf 843877)) (lf 3195157)) (node (node (lf 14698373275) (lf 981891933365026870) (lf 14698373275) (lf 14698373275)) (node (lf 12027736550504854511682) (lf 109961632284700) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906726059) (lf 122609506091088) (lf 15906726059) (lf 15906726059)) (lf 3547567)) (node (node (lf 56628540203047) (lf 1008919577168183374) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027432077) (lf 7527109350565335220276) (lf 14027432077) (lf 14027432077)) (node (lf 2023543) (lf 11140628518) (lf 2023543) (lf 2023543)) (lf 3457393))))) (node (node (node (node (node (lf 90117) (lf 3195253) (lf 90117) (lf 90117)) (node (lf 15503646887) (lf 1008923975214694486) (lf 15503646887) (lf 15503646887)) (node (lf 44535523106831) (lf 918833285130879028) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986896983) (lf 11141021734) (lf 7986896983) (lf 7986896983))) (node (node (lf 2885902347) (lf 119859854393360) (lf 2885902347) (lf 2885902347)) (node (lf 64325524299827) (lf 109963645501456) (lf 64325524299827) (lf 64325524299827)) (node (lf 2040009) (lf 113263120072768) (lf 2040009) (lf 2040009)) (node (lf 1007727) (lf 8560136024794692288562) (lf 1007727) (lf 1007727))) (node (node (lf 29139004497941) (lf 107214463729710) (lf 29139004497941) (lf 29139004497941)) (node (lf 67623924883483) (lf 7527109335172172431384) (lf 67623924883483) (lf 67623924883483)) (node (lf 106994141370981130044981282) (lf 76972189843468) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424537)) (node (node (lf 18143888187405) (lf 1135007172595253302) (lf 18143888187405) (lf 18143888187405)) (node (lf 113812943986823) (lf 918844285615964188) (lf 113812943986823) (lf 113812943986823)) (node (lf 9224444023324234301610) (lf 9126969352) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293509))) (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 10994736881380117200906) (lf 1135043458626453624) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1712209) (lf 8265060178308352278580) (lf 1712209) (lf 1712209)) (node (lf 66528306077753) (lf 103366441533496) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 42332338626565) (lf 83567178965016) (lf 42332338626565) (lf 42332338626565)) (node (lf 31339772698647) (lf 927853678659469328) (lf 31339772698647) (lf 31339772698647)) (node (lf 16846119067) (lf 1008926169741606976) (lf 16846119067) (lf 16846119067)) (node (lf 8658067577) (lf 7674755365147364638780) (lf 8658067577) (lf 8658067577))) (node (node (lf 10268893319) (lf 119857706909742) (lf 10268893319) (lf 10268893319)) (node (lf 33539064504349) (lf 1135017067461705752) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315726437) (lf 14966669354) (lf 7315726437) (lf 7315726437)) (lf 3227943)) (node (node (lf 516129) (lf 13422297123) (lf 516129) (lf 516129)) (node (lf 128107132035209) (lf 1116991671687872558) (lf 128107132035209) (lf 128107132035209)) (node (lf 909415) (lf 91268860657676) (lf 909415) (lf 909415)) (lf 3408207))) (node (node (node (lf 2617319431) (lf 10939293760) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 837755296490422288) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1008921229322191048) (lf 927841584031465526) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8255332443) (lf 12617416764) (lf 8255332443) (lf 8255332443))) (node (node (lf 5301723143) (lf 1008913529116033048) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651925142) (lf 900805697581842456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101173917) (lf 1008926176720978010) (lf 15101173917) (lf 15101173917)) (lf 3219847)) (node (node (lf 10330428900450345598984) (lf 918833290969448500) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16980091061) (lf 85766202310684) (lf 16980091061) (lf 16980091061)) (node (lf 16040927463) (lf 14966980688) (lf 16040927463) (lf 16040927463)) (lf 3195187)) (node (node (lf 1564827) (lf 138549404860480) (lf 1564827) (lf 1564827)) (node (lf 113813212455051) (lf 123151745286190) (lf 113813212455051) (lf 113813212455051)) (node (lf 1657395038999380048) (lf 8707691942095406694412) (lf 1657395038999380048) (lf 1657395038999380048)) (lf 3391835))) (node (node (node (lf 13745036271621) (lf 107214463729680) (lf 13745036271621) (lf 13745036271621)) (node (lf 133602945179827) (lf 819754091852234768) (lf 133602945179827) (lf 133602945179827)) (node (lf 12618104422856248573974) (lf 109963645550650) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329366077) (lf 13556940874) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1204243) (lf 107212853215260) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 810731500105793560) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 12818571332) (lf 1843297) (lf 1843297)) (lf 3178765)) (node (node (lf 6107127819) (lf 837769597188259894) (lf 6107127819) (lf 6107127819)) (node (lf 581699) (lf 819740898383806492) (lf 581699) (lf 581699)) (node (lf 15638241481) (lf 111055641018431) (lf 15638241481) (lf 15638241481)) (lf 3522875)) (node (node (lf 10805813401) (lf 927853684363739212) (lf 10805813401) (lf 10805813401)) (node (lf 59928820162629) (lf 1117015860944044078) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528306159669) (lf 12616957972) (lf 66528306159669) (lf 66528306159669)) (lf 3178857)))) (node (node (node (node (lf 155659) (lf 3375481) (lf 155659) (lf 155659)) (node (lf 1908903) (lf 1135024764781297750) (lf 1908903) (lf 1908903)) (node (lf 100949364644900102929432590) (lf 1008905279020466228) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712130803) (lf 11409063978) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476770955) (lf 136350381572112) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864341) (lf 112155286831120) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101141145) (lf 136352864600128) (lf 15101141145) (lf 15101141145)) (node (lf 2105595) (lf 909828284765208632) (lf 2105595) (lf 2105595))) (node (node (lf 10182836931262867980292) (lf 107214866432046) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916399648923) (lf 109961363849240) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876131) (lf 1062954524816015372) (lf 1876131) (lf 1876131)) (lf 3391773)) (node (node (lf 10478020867438799962132) (lf 109963646361658) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 127007486173319) (lf 8265060165114212745244) (lf 127007486173319) (lf 127007486173319)) (node (lf 68726792478797) (lf 97865662087176) (lf 68726792478797) (lf 68726792478797)) (lf 3227975))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 1400973) (lf 819738698689216528) (lf 1400973) (lf 1400973)) (node (lf 6510223439) (lf 8265123228703135580212) (lf 6510223439) (lf 6510223439)) (node (lf 13872528070710259417144) (lf 114361557975096) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537246859) (lf 109962102767640) (lf 10537246859) (lf 10537246859)) (node (lf 65424633258023) (lf 1008919572671741968) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980386011) (lf 927853686846767180) (lf 16980386011) (lf 16980386011)) (node (lf 1056889) (lf 8707800054874742849596) (lf 1056889) (lf 1056889))) (node (node (lf 14429642887) (lf 123151745310766) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311925) (lf 8265060162915189489688) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315693637) (lf 12819333180) (lf 7315693637) (lf 7315693637)) (lf 3195179)) (node (node (lf 516123) (lf 112161125400640) (lf 516123) (lf 516123)) (node (lf 50033081294923) (lf 109963377033262) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960495) (lf 9395798028) (lf 7449960495) (lf 7449960495)) (lf 3244369))) (node (node (node (lf 2617434119) (lf 119859854393379) (lf 2617434119) (lf 2617434119)) (node (lf 32439284441139) (lf 1008892084880637968) (lf 32439284441139) (lf 32439284441139)) (node (lf 123159329734856) (lf 1135007169977516086) (lf 123159329734856) (lf 123159329734856)) (node (lf 16980599019) (lf 671812) (lf 16980599019) (lf 16980599019))) (node (node (lf 113259295359110) (lf 1135014318682636312) (lf 113259295359110) (lf 113259295359110)) (node (lf 35737953558581) (lf 9150287705672744402968) (lf 35737953558581) (lf 35737953558581)) (node (lf 2072733) (lf 1135030264822464608) (lf 2072733) (lf 2072733)) (lf 3293443)) (node (node (lf 10805780617) (lf 963877534721294388) (lf 10805780617) (lf 10805780617)) (node (lf 516155) (lf 981870486713909276) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 15570821224) (lf 16040911015) (lf 16040911015)) (lf 3424565)) (node (node (lf 8191210140627507527822) (lf 113263121031246) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478226456770) (lf 123158724870190) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7986913395) (lf 909804095509397516) (lf 7986913395) (lf 7986913395)) (lf 3408225))) (node (node (node (lf 110511187370119) (lf 107214866432016) (lf 110511187370119) (lf 110511187370119)) (node (lf 133603213631667) (lf 927840484519739408) (lf 133603213631667) (lf 133603213631667)) (node (lf 1843415) (lf 1135009369000771642) (lf 1843415) (lf 1843415)) (node (lf 14020102025499227553852) (lf 13959594064) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5570207763) (lf 927831143905607708) (lf 5570207763) (lf 5570207763)) (node (lf 16711622839) (lf 8264952076524132401176) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450596896) (lf 12818907144) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3375377)) (node (node (lf 10537361547) (lf 109964250497078) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 9150404801462079504412) (lf 1663171) (lf 1663171)) (node (lf 8255283307) (lf 108858027163718) (lf 8255283307) (lf 8255283307)) (lf 3350935)) (node (node (lf 319523) (lf 1008918473160097827) (lf 319523) (lf 319523)) (node (lf 12249124497688531386436) (lf 819754092523339828) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 66528306044981) (lf 15570108436) (lf 66528306044981) (lf 66528306044981)) (lf 3195245)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 1908921) (lf 1117012565295038554) (lf 1908921) (lf 1908921)) (node (lf 114912858267791) (lf 927851486481334324) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880247) (lf 11409457194) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476885643) (lf 878287699444989976) (lf 11476885643) (lf 11476885643)) (node (lf 103916265447603) (lf 123151745286160) (lf 103916265447603) (lf 103916265447603)) (node (lf 1794139) (lf 1008918473160097856) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 7674755362948341383224) (lf 2056439) (lf 2056439))) (node (node (lf 1677910023) (lf 13086752814) (lf 1677910023) (lf 1677910023)) (node (lf 9224227824150620029098) (lf 1008889885857677336) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 1826836) (lf 1892515) (lf 1892515)) (lf 3359007)) (node (node (lf 12684861595) (lf 963872585778118714) (lf 12684861595) (lf 12684861595)) (node (lf 8486466154191170060422) (lf 9298167905236374257692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484331) (lf 108860778528776) (lf 16980484331) (lf 16980484331)) (lf 3162443))) (node (node (node (lf 4630585349) (lf 13086515216) (lf 4630585349) (lf 4630585349)) (node (lf 1941693) (lf 918817891967762448) (lf 1941693) (lf 1941693)) (node (lf 53331750395921) (lf 9298167918430513791028) (lf 53331750395921) (lf 53331750395921)) (node (lf 17249018041) (lf 12348981304) (lf 17249018041) (lf 17249018041))) (node (node (lf 1171471) (lf 918817891968114712) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 1008926169741606928) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794205) (lf 1135019269706186828) (lf 1794205) (lf 1794205)) (node (lf 1056833) (lf 909835981346619460) (lf 1056833) (lf 1056833))) (node (node (lf 13745439023113) (lf 138549404860462) (lf 13745439023113) (lf 13745439023113)) (node (lf 11658900734477227950108) (lf 9150512885654113337368) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1892455) (lf 778308) (lf 1892455) (lf 1892455)) (lf 3326251)) (node (node (lf 778263) (lf 117658683621440) (lf 778263) (lf 778263)) (node (lf 50033081278475) (lf 918836583665713198) (lf 50033081278475) (lf 50033081278475)) (node (lf 131407344877774) (lf 127552744914956) (lf 131407344877774) (lf 131407344877774)) (lf 3277139))) (node (node (node (lf 13355786375) (lf 138549404860483) (lf 13355786375) (lf 13355786375)) (node (lf 32439284424723) (lf 102258474074128) (lf 32439284424723) (lf 32439284424723)) (node (lf 63228026183699) (lf 1117002670965456950) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846315707) (lf 114362497499206) (lf 16846315707) (lf 16846315707))) (node (node (lf 18143082815497) (lf 810737553593761820) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524816023607) (lf 837753097467314200) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 8265123241897275113548) (lf 794719) (lf 794719)) (lf 3482023)) (node (node (lf 1269787) (lf 1008905279020490804) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 6715425576528734748700) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 15838576735) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522871)) (node (node (lf 4362346525) (lf 123158725419104) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 981896874993221678) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896947) (lf 8707773006888699510796) (lf 7986896947) (lf 7986896947)) (lf 3514795))) (node (node (node (lf 13490004101) (lf 13423370256) (lf 13490004101) (lf 13490004101)) (node (lf 8929043885775664726162) (lf 1116991671687872528) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101255881) (lf 1117002671233892410) (lf 15101255881) (lf 15101255881)) (node (lf 17249050861) (lf 15838642284) (lf 17249050861) (lf 17249050861))) (node (node (lf 82814444134824463330082835) (lf 981891931620196380) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16711622809) (lf 900819991233216536) (lf 16711622809) (lf 16711622809)) (node (lf 1843361) (lf 891787499385962504) (lf 1843361) (lf 1843361)) (lf 3522833)) (node (node (lf 14698111123) (lf 963870386754863158) (lf 14698111123) (lf 14698111123)) (node (lf 1459221259480481796) (lf 8264979100320919928860) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040960235) (lf 1044946171204460618) (lf 16040960235) (lf 16040960235)) (lf 3473729)) (node (node (lf 1400995) (lf 1117004868713644108) (lf 1400995) (lf 1400995)) (node (lf 15906480331) (lf 9297978767246163886132) (lf 15906480331) (lf 15906480331)) (node (lf 13724918087124272316468) (lf 97867675353126) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3375473)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 32438747488267) (lf 1117015865977405536) (lf 32438747488267) (lf 32438747488267)) (node (lf 8191291231262545068174) (lf 1117002670831239220) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2039929) (lf 114361155321906) (lf 2039929) (lf 2039929))) (node (node (lf 1155085) (lf 819744752580083736) (lf 1155085) (lf 1155085)) (node (lf 12617949362) (lf 113263120072720) (lf 12617949362) (lf 12617949362)) (node (lf 12765696389844703002650) (lf 1117005965339246656) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2023615) (lf 909830483788464188) (lf 2023615) (lf 2023615))) (node (node (lf 3691175943) (lf 112163272884270) (lf 3691175943) (lf 3691175943)) (node (lf 1548349) (lf 963880281621315608) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 127550328922132) (lf 1990851) (lf 1990851)) (lf 3490079)) (node (node (lf 846764701413228684) (lf 1008913531397734458) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15638012103) (lf 98960341893166) (lf 15638012103) (lf 15638012103)) (node (lf 16980484301) (lf 129751499767816) (lf 16980484301) (lf 16980484301)) (lf 3342667))) (node (node (node (lf 9463472261) (lf 10939293742) (lf 9463472261) (lf 9463472261)) (node (lf 25841409253391) (lf 1116976278524854288) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858317001) (lf 7527109351664846848054) (lf 114912858317001) (lf 114912858317001)) (node (lf 8389615731) (lf 114361826410556) (lf 8389615731) (lf 8389615731))) (node (node (lf 5301739535) (lf 963877532842246168) (lf 5301739535) (lf 5301739535)) (node (lf 100617327796375) (lf 6641530511643681980440) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843405) (lf 981902379933450326) (lf 1843405) (lf 1843405)) (node (lf 141304157634784) (lf 1062963868517138500) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 31337759285257) (lf 98966985769012) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685107357) (lf 9150593950447406153752) (lf 12685107357) (lf 12685107357)) (node (lf 7449927719) (lf 13557555274) (lf 7449927719) (lf 7449927719)) (lf 3457327)) (node (node (lf 1319055) (lf 123156241842240) (lf 1319055) (lf 1319055)) (node (lf 99740291179273090748661770) (lf 13422297134) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8657936489) (lf 7305658327697637818380) (lf 8657936489) (lf 8657936489)) (lf 3473751))) (node (node (node (lf 13356032135) (lf 107212852920336) (lf 13356032135) (lf 13356032135)) (node (lf 92487031319405306755432466) (lf 119852807602192) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 65426781003847) (lf 9150512902146787754038) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298289549712696230074) (lf 13288505414) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10035389073414974177288) (lf 878301993364799516) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524279119897) (lf 1008889885857529880) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843423) (lf 9298167932724164952142) (lf 1843423) (lf 1843423)) (lf 3227913)) (node (node (lf 6107144219) (lf 1135006070465789987) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601568) (lf 7527082315773431414812) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1621361843598311524) (lf 1826932) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3391803)) (node (node (lf 6509830169) (lf 138551887888419) (lf 6509830169) (lf 6509830169)) (node (lf 44535388921869) (lf 1008923970718318638) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577880243) (lf 11140382740) (lf 16577880243) (lf 16577880243)) (lf 3228003))) (node (node (node (lf 1812045835) (lf 113262784528400) (lf 1812045835) (lf 1812045835)) (node (lf 33538930286643) (lf 918834384642424848) (lf 33538930286643) (lf 33538930286643)) (node (lf 16711868569) (lf 9298077849736501100602) (lf 16711868569) (lf 16711868569)) (node (lf 1056887) (lf 909818389160558630) (lf 1056887) (lf 1056887))) (node (node (lf 15944596496403) (lf 1116999920441557020) (lf 15944596496403) (lf 15944596496403)) (node (lf 33539064422427) (lf 9150404799263056248856) (lf 33539064422427) (lf 33539064422427)) (node (lf 942181) (lf 76972189450252) (lf 942181) (lf 942181)) (lf 3277077)) (node (node (lf 8043618171440365453450) (lf 1008906383028650038) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027664488512300269574) (lf 918820090991345692) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943819) (lf 127550328922194) (lf 16040943819) (lf 16040943819)) (lf 3178821)) (node (node (lf 56628540137479) (lf 1008919579315667022) (lf 56628540137479) (lf 56628540137479)) (node (lf 15906480269) (lf 8264979113515059462196) (lf 15906480269) (lf 15906480269)) (node (lf 8121147507) (lf 108862791794726) (lf 8121147507) (lf 8121147507)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3277173) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 1008923977362178134) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 61028197556295) (lf 927840484519837748) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896951) (lf 97867943788586) (lf 7986896951) (lf 7986896951))) (node (node (lf 5033517067) (lf 123151745048592) (lf 5033517067) (lf 5033517067)) (node (lf 64324987412501) (lf 918836583665713168) (lf 64324987412501) (lf 64324987412501)) (node (lf 1646745) (lf 117661166649408) (lf 1646745) (lf 1646745)) (node (lf 974943) (lf 8707709977384637136946) (lf 974943) (lf 974943))) (node (node (lf 29139004465157) (lf 100066497314862) (lf 29139004465157) (lf 29139004465157)) (node (lf 94905178124558541550665754) (lf 7600896311467144855576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 909832137485139980) (lf 1892581) (lf 1892581)) (lf 3490073)) (node (node (lf 33537050976269) (lf 1135014320695902262) (lf 33537050976269) (lf 33537050976269)) (node (lf 127007083520135) (lf 1008916278163537948) (lf 127007083520135) (lf 127007083520135)) (node (lf 1941613) (lf 828737101985120264) (lf 1941613) (lf 1941613)) (lf 3342661))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 12550758539) (lf 702645106632753168) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412365) (lf 9150503893848021368884) (lf 53331750412365) (lf 53331750412365)) (node (lf 13872528070710259515496) (lf 12348588088) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 42333143965709) (lf 89620398735384) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424767508519) (lf 963882476215304208) (lf 65424767508519) (lf 65424767508519)) (node (lf 1126021967331803290) (lf 1117015860944044096) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1056893) (lf 8707773033276978577468) (lf 1056893) (lf 1056893))) (node (node (lf 12282175639) (lf 119859854393390) (lf 12282175639) (lf 12282175639)) (node (lf 68723570860085) (lf 7600977376260437671960) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852597349) (lf 12819251250) (lf 7852597349) (lf 7852597349)) (lf 3309863)) (node (node (lf 778273) (lf 13423108160) (lf 778273) (lf 778273)) (node (lf 15638012041) (lf 1135006070465789998) (lf 15638012041) (lf 15638012041)) (node (lf 909391) (lf 97865930522636) (lf 909391) (lf 909391)) (lf 3457359))) (node (node (node (lf 4764803079) (lf 112163272884259) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 85766202163216) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912791199944) (lf 963870381587300406) (lf 114912791199944) (lf 114912791199944)) (node (lf 8255332411) (lf 13288128580) (lf 8255332411) (lf 8255332411))) (node (node (lf 5301985295) (lf 1116982327987077144) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651826838) (lf 7526974227183351070744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980385949) (lf 1117012567778066522) (lf 16980385949) (lf 16980385949)) (lf 3227907)) (node (node (lf 10330428900450345582600) (lf 927840490224205876) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16980091037) (lf 109961632137244) (lf 16980091037) (lf 16980091037)) (node (lf 16577798375) (lf 1564754) (lf 16577798375) (lf 16577798375)) (lf 3277107)) (node (node (lf 1826971) (lf 138551552344128) (lf 1826971) (lf 1826971)) (node (lf 129207314784459) (lf 136347495432238) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657395038999347280) (lf 828739305035202572) (lf 1657395038999347280) (lf 1657395038999347280)) (lf 3490139))) (node (node (node (lf 1188959098322862084) (lf 100066497314832) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102816485367955) (lf 98960341893136) (lf 102816485367955) (lf 102816485367955)) (node (lf 16577650887) (lf 918836583665762362) (lf 16577650887) (lf 16577650887)) (node (lf 14020102025499227619436) (lf 13959315536) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1543675923) (lf 109962102800412) (lf 1543675923) (lf 1543675923)) (node (lf 101717107974297) (lf 900818891721572376) (lf 101717107974297) (lf 101717107974297)) (node (lf 1585337444088922192) (lf 122609505796159) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3244301)) (node (node (lf 6107389979) (lf 100066497396790) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 900819991501651996) (lf 614467) (lf 614467)) (node (lf 16712016073) (lf 127550328922180) (lf 16712016073) (lf 16712016073)) (lf 3277117)) (node (node (lf 15100813465) (lf 927853686511222860) (lf 15100813465) (lf 15100813465)) (node (lf 44535388872717) (lf 1135030259721961518) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727329415221) (lf 557076) (lf 68727329415221) (lf 68727329415221)) (lf 3211625)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 12416508041) (lf 1135024766928781398) (lf 12416508041) (lf 12416508041)) (node (lf 114912858300615) (lf 1116991671687970868) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712130791) (lf 108863060230186) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624254603) (lf 136352529055760) (lf 13624254603) (lf 13624254603)) (node (lf 64325524299797) (lf 113254932676624) (lf 64325524299797) (lf 64325524299797)) (node (lf 16711950489) (lf 138551887888448) (lf 16711950489) (lf 16711950489)) (node (lf 2105591) (lf 936849882932084792) (lf 2105591) (lf 2105591))) (node (node (lf 10182836931263069331460) (lf 4295344163) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 138001394393267) (lf 918817891968090136) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925351) (lf 1062926485121916940) (lf 1925351) (lf 1925351)) (lf 3473693)) (node (node (lf 10478020867438799962124) (lf 109964250529850) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8486466157489772093634) (lf 9150503880653881835548) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8389501029) (lf 101164197019656) (lf 8389501029) (lf 8389501029)) (lf 3260743))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1941675) (lf 837753097467133968) (lf 1941675) (lf 1941675)) (node (lf 53331750412305) (lf 9150566944242804670516) (lf 53331750412305) (lf 53331750412305)) (node (lf 13872528070710125199416) (lf 12348702776) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537246853) (lf 109964250251288) (lf 10537246853) (lf 10537246853)) (node (lf 65424633258007) (lf 1117005965339246608) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101288605) (lf 981896882375311436) (lf 15101288605) (lf 15101288605)) (node (lf 8658034785) (lf 936852084371357756) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429905047) (lf 123158389325870) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311901) (lf 9150503878454858579992) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 12617244732) (lf 7852564549) (lf 7852564549)) (lf 3244331)) (node (node (lf 778267) (lf 112155286855744) (lf 778267) (lf 778267)) (node (lf 58829174317131) (lf 1008906378532012078) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449731119) (lf 108861046964236) (lf 7449731119) (lf 7449731119)) (lf 3162451))) (node (node (node (lf 4765048839) (lf 119857706909763) (lf 4765048839) (lf 4765048839)) (node (lf 30240126951443) (lf 1134992876326060048) (lf 30240126951443) (lf 30240126951443)) (node (lf 63228026216531) (lf 918844287360794678) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980599003) (lf 15570108484) (lf 16980599003) (lf 16980599003))) (node (node (lf 9346855575561) (lf 89620667023388) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772813337) (lf 9297861658262689251352) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980222109) (lf 1135043458961997944) (lf 16980222109) (lf 16980222109)) (lf 3318163)) (node (node (lf 12416458905) (lf 981883685752750132) (lf 12416458905) (lf 12416458905)) (node (lf 516151) (lf 1008892084880785436) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 15571083368) (lf 16577781959) (lf 16577781959)) (lf 3359031)) (node (node (lf 1318945) (lf 117661167280214) (lf 1318945) (lf 1318945)) (node (lf 8043708269824413548682) (lf 136352864600110) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7852679251) (lf 936825693676273676) (lf 7852679251) (lf 7852679251)) (lf 3440993))) (node (node (node (lf 13490004103) (lf 10939269136) (lf 13490004103) (lf 13490004103)) (node (lf 133602945163411) (lf 963869282075574288) (lf 133602945163411) (lf 133602945163411)) (node (lf 1761481) (lf 918844287629230138) (lf 1761481) (lf 1761481)) (node (lf 14020102025498824900668) (lf 950354) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 3422773267) (lf 963859940924637212) (lf 3422773267) (lf 3422773267)) (node (lf 136901614297241) (lf 9150395792063801491480) (lf 136901614297241) (lf 136901614297241)) (node (lf 12987084341976450596896) (lf 14966390792) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3440913)) (node (node (lf 12550643867) (lf 918834390481076278) (lf 12550643867) (lf 12550643867)) (node (lf 1459221259950268482) (lf 837755296893321244) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 7315742795) (lf 1044943972181205062) (lf 7315742795) (lf 7315742795)) (lf 3375425)) (node (node (lf 352291) (lf 1008918477656555596) (lf 352291) (lf 352291)) (node (lf 12249124497688531386380) (lf 900819993112264756) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 68727329300533) (lf 15838576660) (lf 68727329300533) (lf 68727329300533)) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 1908873) (lf 1117012567442522202) (lf 1908873) (lf 1908873)) (node (lf 131405532717255) (lf 963880283500363828) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781943) (lf 101167015591986) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624369291) (lf 89620398587928) (lf 13624369291) (lf 13624369291)) (node (lf 103366442524850) (lf 136347495432208) (lf 103366442524850) (lf 103366442524850)) (node (lf 67626072694811) (lf 1117004865827602496) (lf 67626072694811) (lf 67626072694811)) (node (lf 2056431) (lf 8707773031077955321912) (lf 2056431) (lf 2056431))) (node (node (lf 3691192343) (lf 13423370286) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 1116976278525181976) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 14965833748) (lf 1990891) (lf 1990891)) (lf 3408159)) (node (node (lf 10805813389) (lf 981886984287633466) (lf 10805813389) (lf 10805813389)) (node (lf 8486466157489704943750) (lf 9298275991627431346204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726093) (lf 114358336749576) (lf 15906726093) (lf 15906726093)) (lf 3195211))) (node (node (node (lf 1409392645) (lf 10939293712) (lf 1409392645) (lf 1409392645)) (node (lf 1941645) (lf 927825091356721168) (lf 1941645) (lf 1941645)) (node (lf 5436448785) (lf 9298276004821570879540) (lf 5436448785) (lf 5436448785)) (node (lf 16712016057) (lf 12617023548) (lf 16712016057) (lf 16712016057))) (node (node (lf 1140973579) (lf 918841536568459288) (lf 1140973579) (lf 1140973579)) (node (lf 101717107957927) (lf 1117015860944044048) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980336845) (lf 1008919579651211342) (lf 16980336845) (lf 16980336845)) (node (lf 8657838145) (lf 936859778536783940) (lf 8657838145) (lf 8657838145))) (node (node (lf 31337759301653) (lf 819754099167117364) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685107381) (lf 9298086838244058185752) (lf 12685107381) (lf 12685107381)) (node (lf 7449944167) (lf 1826884) (lf 7449944167) (lf 7449944167)) (lf 3359023)) (node (node (lf 86441664369572614215221262) (lf 117660831105088) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829979607051) (lf 1008908577555300398) (lf 58829979607051) (lf 58829979607051)) (node (lf 7449976937) (lf 129751768203276) (lf 7449976937) (lf 7449976937)) (lf 3293523))) (node (node (node (lf 13355835527) (lf 89620398407696) (lf 13355835527) (lf 13355835527)) (node (lf 63225878470707) (lf 4295344144) (lf 63225878470707) (lf 63225878470707)) (node (lf 12470512453668972421186) (lf 1135017069474971702) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846250203) (lf 13288226886) (lf 16846250203) (lf 16846250203))) (node (node (lf 44531361882121) (lf 810733699330375708) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279136281) (lf 83567179055128) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 9150593979034708475980) (lf 778331) (lf 778331)) (lf 3383707)) (node (node (lf 1946378259) (lf 1008913530995081268) (lf 1946378259) (lf 1946378259)) (node (lf 11806208975238779568160) (lf 6862999529118679597084) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1908841) (lf 15839518828) (lf 1908841) (lf 1908841)) (lf 3178809)) (node (node (lf 6509830173) (lf 123158725681248) (lf 6509830173) (lf 6509830173)) (node (lf 1679437) (lf 1008918473160097838) (lf 1679437) (lf 1679437)) (node (lf 8255332435) (lf 8560226075896518934540) (lf 8255332435) (lf 8255332435)) (lf 3539297))) (node (node (node (lf 13490135177) (lf 112161125400592) (lf 13490135177) (lf 13490135177)) (node (lf 8929061900174174208146) (lf 1135006070465789968) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16711950551) (lf 1135017069743407162) (lf 16711950551) (lf 16711950551)) (node (lf 17249050813) (lf 6936804525309719674918) (lf 17249050813) (lf 17249050813))) (node (node (lf 12013723795) (lf 1008895937198424092) (lf 12013723795) (lf 12013723795)) (node (lf 1116994424628740248) (lf 7527091320773662916632) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 17248821457) (lf 74773166702600) (lf 17248821457) (lf 17248821457)) (lf 3391763)) (node (node (lf 12550627467) (lf 963877534855512118) (lf 12550627467) (lf 12550627467)) (node (lf 11953940561512599404548) (lf 9150422815860589019164) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846266603) (lf 1062960575552520266) (lf 16846266603) (lf 16846266603)) (lf 3506497)) (node (node (lf 1466531) (lf 1135019267223158860) (lf 1466531) (lf 1466531)) (node (lf 13758980237) (lf 837768491032854580) (lf 13758980237) (lf 13758980237)) (node (lf 13724936101522781798452) (lf 101166210285606) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 58827831894059) (lf 1135030262339436640) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092566125297806) (lf 1135017069340753972) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528440393833) (lf 127555295051826) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15944059559947) (lf 878301993096364056) (lf 15944059559947) (lf 15944059559947)) (node (lf 12617973941) (lf 123158724870160) (lf 12617973941) (lf 12617973941)) (node (lf 12765696389844702937114) (lf 981902372551442496) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1958079) (lf 936852081955340348) (lf 1958079) (lf 1958079))) (node (node (lf 5838659591) (lf 113262784528430) (lf 5838659591) (lf 5838659591)) (node (lf 35738222026805) (lf 981894680130830360) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990819) (lf 12819152934) (lf 1990819) (lf 1990819)) (lf 3522847)) (node (node (lf 270363) (lf 1116994973108994106) (lf 270363) (lf 270363)) (node (lf 13490512009) (lf 109963242799150) (lf 13490512009) (lf 13490512009)) (node (lf 1135037413930598604) (lf 9127755784) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3391821))) (node (node (node (lf 9396355205) (lf 107214463729699) (lf 9396355205) (lf 9396355205)) (node (lf 61026049810471) (lf 1134990677302771728) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709085573325) (lf 9150422830154240180278) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389615723) (lf 12617138236) (lf 8389615723) (lf 8389615723))) (node (node (lf 3154239499) (lf 981874339165716504) (lf 3154239499) (lf 3154239499)) (node (lf 135801968418983) (lf 6715317487938654404632) (lf 135801968418983) (lf 135801968418983)) (node (lf 2072801) (lf 1008923977697722454) (lf 2072801) (lf 2072801)) (node (lf 3162371) (lf 8707800062571324244042) (lf 3162371) (lf 3162371))) (node (node (lf 31338296188937) (lf 98960543318068) (lf 31338296188937) (lf 31338296188937)) (node (lf 16980091067) (lf 9298275989428408090648) (lf 16980091067) (lf 16980091067)) (node (lf 7986798663) (lf 14966931530) (lf 7986798663) (lf 7986798663)) (lf 3506479)) (node (node (lf 1564833) (lf 123158389325888) (lf 1564833) (lf 1564833)) (node (lf 99740291233316286277107722) (lf 112155286831150) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315726417) (lf 6936777489418304241676) (lf 7315726417) (lf 7315726417)) (lf 3490135))) (node (node (node (lf 7305658333200028598407) (lf 10939121680) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92487031319406406267060242) (lf 123151745138704) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 47834326425623) (lf 8265123229802647207990) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072701) (lf 114362765934666) (lf 2072701) (lf 2072701))) (node (node (lf 10035389081661512728588) (lf 837759151358033948) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 66524816023577) (lf 1116976278525034520) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 8265123247394833252438) (lf 1827035) (lf 1827035)) (lf 3260681)) (node (node (lf 3959644179) (lf 1135006073083625524) (lf 3959644179) (lf 3959644179)) (node (lf 11806492703664705568800) (lf 8264952078723155656732) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712016103) (lf 846777891391242296) (lf 16712016103) (lf 16712016103)) (lf 3440955)) (node (node (lf 4362346513) (lf 138551888207996) (lf 4362346513) (lf 4362346513)) (node (lf 59928551710789) (lf 1135024762163740718) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846315699) (lf 11408850964) (lf 16846315699) (lf 16846315699)) (lf 3260771))) (node (node (node (lf 2885787659) (lf 117658683621392) (lf 2885787659) (lf 2885787659)) (node (lf 31339638579221) (lf 1008906378532012048) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843401) (lf 9298167921729048674362) (lf 1843401) (lf 1843401)) (node (lf 1056879) (lf 8707755006783841157158) (lf 1056879) (lf 1056879))) (node (node (lf 29138736029715) (lf 1134996726765027356) (lf 29138736029715) (lf 29138736029715)) (node (lf 67624059232299) (lf 9297978751853001097240) (lf 67624059232299) (lf 67624059232299)) (node (lf 942183) (lf 12818939916) (lf 942183) (lf 942183)) (lf 3293461)) (node (node (lf 1286173) (lf 1008913531129298998) (lf 1286173) (lf 1286173)) (node (lf 12027736546106338197510) (lf 1008892084880932892) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250187) (lf 129749620613202) (lf 16846250187) (lf 16846250187)) (lf 3195205)) (node (node (lf 10847144907794593103878) (lf 1135020366734786638) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062963875027697804) (lf 9150422829054728552500) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121147495) (lf 114360350015526) (lf 8121147495) (lf 8121147495)) (lf 3506545))))) (node (node (node (node (node (lf 286725) (lf 3309941) (lf 286725) (lf 286725)) (node (lf 1515687) (lf 1117010366271782998) (lf 1515687) (lf 1515687)) (node (lf 43435743043599) (lf 963869282075672628) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986798647) (lf 101166478721066) (lf 7986798647) (lf 7986798647))) (node (node (lf 9597722763) (lf 123156241842192) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286613) (lf 1008908577555300368) (lf 33538930286613) (lf 33538930286613)) (node (lf 2039961) (lf 119860189937728) (lf 2039961) (lf 2039961)) (node (lf 974911) (lf 909824986230325298) (lf 974911) (lf 974911))) (node (node (lf 10182836931263069331474) (lf 107214597963822) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 94905178124558541550600218) (lf 9150422813661565763608) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 909804096918732812) (lf 1990885) (lf 1990885)) (lf 3244315)) (node (node (lf 85835946946058649289785356) (lf 102265520652346) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127008023109831) (lf 1117002669220626460) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501035) (lf 91268592222216) (lf 8389501035) (lf 8389501035)) (lf 3162439))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 1053944578863022218) (lf 83565970915344) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5436465229) (lf 9298077846437966217268) (lf 5436465229) (lf 5436465229)) (node (lf 13872528070710259515448) (lf 108863999754296) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9887797105876965343236) (lf 83567380529176) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 65424767508503) (lf 1008918473160097808) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843419) (lf 1135030259721961536) (lf 1843419) (lf 1843419)) (node (lf 8658067553) (lf 909830486607085628) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159251) (lf 123151745138723) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 7896125281440327368728) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 12819300408) (lf 7047258181) (lf 7047258181)) (lf 3326247)) (node (node (lf 221207) (lf 13422321728) (lf 221207) (lf 221207)) (node (lf 1044949476249747592) (lf 837769590141796398) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 909359) (lf 101164465455116) (lf 909359) (lf 909359)) (lf 3490127))) (node (node (node (lf 2617368583) (lf 113260637044803) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943849737030778894) (lf 109961631989776) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123159329751244) (lf 1008906378532094006) (lf 123159329751244) (lf 123159329751244)) (node (lf 8255135803) (lf 13556596804) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892706443) (lf 1116999920173121560) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 7600761203478323494936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2072781) (lf 1135026966287581274) (lf 2072781) (lf 2072781)) (lf 3260675)) (node (node (lf 10268893321) (lf 927848737702264884) (lf 10268893321) (lf 10268893321)) (node (lf 1135011022429913244) (lf 918820090991198236) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15638257863) (lf 778322) (lf 15638257863) (lf 15638257863)) (lf 3309875)) (node (node (lf 1237135) (lf 112163609141324) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 138546787123246) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395038865129552) (lf 7674692288364302270476) (lf 1657395038865129552) (lf 1657395038865129552)) (lf 3318163))) (node (node (node (lf 1188963496369373188) (lf 107214597963792) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 133603213615283) (lf 109963242799120) (lf 133603213615283) (lf 133603213615283)) (node (lf 14430036119) (lf 1008908577555349562) (lf 14430036119) (lf 14430036119)) (node (lf 114852675792889672658419772) (lf 127557308317776) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1812111379) (lf 109964250284060) (lf 1812111379) (lf 1812111379)) (node (lf 136901614297269) (lf 7527082313574408159256) (lf 136901614297269) (lf 136901614297269)) (node (lf 1585320401457250336) (lf 74773166194696) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3293453)) (node (node (lf 85232590957988797898440714) (lf 107214598045750) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 680003) (lf 7527091322972686172188) (lf 680003) (lf 680003)) (node (lf 1117020816129425608) (lf 129749620613188) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3309885)) (node (node (lf 123156108116120) (lf 963882483530252364) (lf 123156108116120) (lf 123156108116120)) (node (lf 59928820162573) (lf 1135043453861691438) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727597867109) (lf 13288128532) (lf 68727597867109) (lf 68727597867109)) (lf 3309929)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637733513) (lf 1008926174237950042) (lf 15637733513) (lf 15637733513)) (node (lf 131405666967755) (lf 1135006070465888308) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712130743) (lf 111062083518506) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476787339) (lf 138549404860432) (lf 11476787339) (lf 11476787339)) (node (lf 11363464596172608782356) (lf 117653516058640) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16711753881) (lf 963882476215304256) (lf 16711753881) (lf 16711753881)) (node (lf 2105583) (lf 1062950674377506872) (lf 2105583) (lf 2105583))) (node (node (lf 1237015) (lf 10939269166) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 927825091357048856) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 1564692) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 10478020867438799912972) (lf 918836589504331834) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 7896134315035445444742) (lf 9298077833243826683932) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501005) (lf 103363220307976) (lf 8389501005) (lf 8389501005)) (lf 3293511))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 15906349227) (lf 83567178874896) (lf 15906349227) (lf 15906349227)) (node (lf 5436465169) (lf 9298140896832749518900) (lf 5436465169) (lf 5436465169)) (node (lf 16712130793) (lf 127555697705016) (lf 16712130793) (lf 16712130793))) (node (node (lf 13758603405) (lf 918817891967852568) (lf 13758603405) (lf 13758603405)) (node (lf 65424633159703) (lf 1135020364117164048) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794253) (lf 1008918480139583564) (lf 1794253) (lf 1794253)) (node (lf 8658034753) (lf 1044938475428446268) (lf 8658034753) (lf 8658034753))) (node (node (lf 7896026202252887867526) (lf 136350381572142) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723570810909) (lf 9298077831044803428376) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906709733) (lf 14966816828) (lf 15906709733) (lf 15906709733)) (lf 3260715)) (node (node (lf 188431) (lf 112163272884288) (lf 188431) (lf 188431)) (node (lf 58829979623499) (lf 1116992771199516718) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943823) (lf 111060070252556) (lf 16040943823) (lf 16040943823)) (lf 3195219))) (node (node (node (lf 9597689991) (lf 123156241842243) (lf 9597689991) (lf 9597689991)) (node (lf 63225610018867) (lf 98959536537616) (lf 63225610018867) (lf 63225610018867)) (node (lf 50033618214931) (lf 963880283634581558) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980598971) (lf 15838576708) (lf 16980598971) (lf 16980598971))) (node (node (lf 44531361898509) (lf 107212853067804) (lf 44531361898509) (lf 44531361898509)) (node (lf 66524279136309) (lf 810731499300438040) (lf 66524279136309) (lf 66524279136309)) (node (lf 1135030266031079580) (lf 8265069198701746569292) (lf 1135030266031079580) (lf 1135030266031079580)) (lf 3326211)) (node (node (lf 12416393353) (lf 981891933230809140) (lf 12416393353) (lf 12416393353)) (node (lf 516143) (lf 1116978477548290076) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 15838576703) (lf 16577781927) (lf 16577781927)) (lf 3424567)) (node (node (lf 2214830105) (lf 117661167542358) (lf 2214830105) (lf 2214830105)) (node (lf 8634004080183119200394) (lf 138551887888430) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679219) (lf 1062926485121695756) (lf 7852679219) (lf 7852679219)) (lf 3473761))) (node (node (node (lf 10268778629) (lf 13086752784) (lf 10268778629) (lf 10268778629)) (node (lf 6863008549520194945170) (lf 981883680853491728) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2040023) (lf 981894682412531770) (lf 2040023) (lf 2040023)) (node (lf 16980599021) (lf 129757942218856) (lf 16980599021) (lf 16980599021))) (node (node (lf 5570256915) (lf 963877533110681628) (lf 5570256915) (lf 5570256915)) (node (lf 12416622745) (lf 6863008534118911098904) (lf 12416622745) (lf 12416622745)) (node (lf 1843409) (lf 74773166587912) (lf 1843409) (lf 1843409)) (lf 3457297)) (node (node (lf 14698127515) (lf 918841538581725238) (lf 14698127515) (lf 14698127515)) (node (lf 1459208065340948484) (lf 900822190524940316) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 7315742763) (lf 1062958370959122502) (lf 7315742763) (lf 7315742763)) (lf 3408193)) (node (node (lf 417827) (lf 1008918473160097859) (lf 417827) (lf 417827)) (node (lf 12249124497688531337228) (lf 8264961099116549947444) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13724936103172250681444) (lf 950292) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3309933)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 127555698213000) (lf 1135026963804553306) (lf 127555698213000) (lf 127555698213000)) (node (lf 113813078204559) (lf 981894682009878580) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577650871) (lf 103366038880306) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624500363) (lf 107212584632344) (lf 13624500363) (lf 13624500363)) (node (lf 103366442524850) (lf 138546787123216) (lf 103366442524850) (lf 103366442524850)) (node (lf 67626072629275) (lf 1135019264605519936) (lf 67626072629275) (lf 67626072629275)) (node (lf 2056383) (lf 8707800052675719594040) (lf 2056383) (lf 2056383))) (node (node (lf 5838675991) (lf 112155286683683) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 1134990677303099416) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 122609505796116) (lf 1925315) (lf 1925315)) (lf 3440927)) (node (node (lf 12684894365) (lf 981891933633462330) (lf 12684894365) (lf 12684894365)) (node (lf 14027399367) (lf 819754091852234798) (lf 14027399367) (lf 14027399367)) (node (lf 16980484325) (lf 9127477256) (lf 16980484325) (lf 16980484325)) (lf 3244363))) (node (node (node (lf 4630618117) (lf 107212852977692) (lf 4630618117) (lf 4630618117)) (node (lf 15906349197) (lf 981868287690473488) (lf 15906349197) (lf 15906349197)) (node (lf 6510223377) (lf 837769590544482358) (lf 6510223377) (lf 6510223377)) (node (lf 1153058410315186360) (lf 108864268189756) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1140973575) (lf 927848735823216664) (lf 1140973575) (lf 1140973575)) (node (lf 101717107957911) (lf 1135030259721961488) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698520733) (lf 1117005970708299854) (lf 14698520733) (lf 14698520733)) (node (lf 17249050873) (lf 1062960569982206020) (lf 17249050873) (lf 17249050873))) (node (node (lf 31337759301641) (lf 837768497676632116) (lf 31337759301641) (lf 31337759301641)) (node (lf 103916399665309) (lf 8265105198911463276568) (lf 103916399665309) (lf 103916399665309)) (node (lf 7047274567) (lf 13289119814) (lf 7047274567) (lf 7047274567)) (lf 3408175)) (node (node (lf 1319067) (lf 119857706909760) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385855918146) (lf 1116994970222805038) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449976913) (lf 9396191244) (lf 7449976913) (lf 7449976913)) (lf 3359063))) (node (node (node (lf 11208417415) (lf 107212584452112) (lf 11208417415) (lf 11208417415)) (node (lf 63225878437907) (lf 13422149648) (lf 63225878437907) (lf 63225878437907)) (node (lf 12470512451469747699730) (lf 8265060179407863906358) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846250171) (lf 127556637229126) (lf 16846250171) (lf 16846250171))) (node (node (lf 10035172900632860393480) (lf 878300893853155356) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953542169) (lf 109961363701784) (lf 35737953542169) (lf 35737953542169)) (node (lf 778327) (lf 9298167931624653324364) (lf 778327) (lf 778327)) (lf 3178761)) (node (node (lf 1946378251) (lf 1116991671687872547) (lf 1946378251) (lf 1946378251)) (node (lf 11806492703664705601592) (lf 810733699129049116) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8121032807) (lf 1564788) (lf 8121032807) (lf 8121032807)) (lf 3326265)) (node (node (lf 2214797329) (lf 136352864952440) (lf 2214797329) (lf 2214797329)) (node (lf 44535388921925) (lf 1117004865827602478) (lf 44535388921925) (lf 44535388921925)) (node (lf 8255332403) (lf 8707800028486463782924) (lf 8255332403) (lf 8255332403)) (lf 3162467))) (node (node (node (lf 900803497552822404) (lf 113254932439056) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8929061901273685835922) (lf 100059853537296) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711868617) (lf 8265060181606887161914) (lf 16711868617) (lf 16711868617)) (node (lf 16980484285) (lf 7305757421183091310630) (lf 16980484285) (lf 16980484285))) (node (node (lf 12013756563) (lf 1008913529384468508) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 7600878297068635340824) (lf 1531963) (lf 1531963)) (node (lf 15101206689) (lf 1044909887320743944) (lf 15101206689) (lf 15101206689)) (lf 3178773)) (node (node (lf 14698111115) (lf 981884785264377910) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 9297996768450533867548) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 122609505812560) (lf 15906726091) (lf 15906726091)) (lf 3522881)) (node (node (lf 1368103) (lf 981897979403911246) (lf 1368103) (lf 1368103)) (node (lf 15906513101) (lf 900822192135553076) (lf 15906513101) (lf 15906513101)) (node (lf 13724936103172250566708) (lf 103365233573926) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3441009)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 58827026554891) (lf 1135030264486920288) (lf 58827026554891) (lf 58827026554891)) (node (lf 8781650092566125265038) (lf 7896125296833490157620) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528440295481) (lf 129754318340146) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 42332338626571) (lf 837759151089598488) (lf 42332338626571) (lf 42332338626571)) (node (lf 1499191) (lf 136352864600080) (lf 1499191) (lf 1499191)) (node (lf 16846119115) (lf 1008923970718318656) (lf 16846119115) (lf 16846119115)) (node (lf 9445859000902036996286) (lf 1062952873400762428) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838921751) (lf 117658683621422) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026781) (lf 1008916277895102488) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 14966636582) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407)) (node (node (lf 270359) (lf 1116999922454822970) (lf 270359) (lf 270359)) (node (lf 15638077641) (lf 918833285130780718) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 6936777487219280986120) (lf 1957999) (lf 1957999)) (lf 3490125))) (node (node (node (lf 1006706695) (lf 107214597963811) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 85764994203664) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085573321) (lf 109963377115190) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389615707) (lf 127555966140476) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301723147) (lf 981891931351760920) (lf 5301723147) (lf 5301723147)) (node (lf 7010591510958326464662) (lf 6862891440528599253016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843357) (lf 1117010368754810966) (lf 1843357) (lf 1843357)) (lf 3187075)) (node (node (lf 10330428900450345598996) (lf 107214463828020) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 139100906021021) (lf 810733698323693596) (lf 139100906021021) (lf 139100906021021)) (node (lf 7986798631) (lf 13960208464) (lf 7986798631) (lf 7986798631)) (lf 3522863)) (node (node (lf 1269911) (lf 136350381572160) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 117653516058670) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395038999380072) (lf 828739301813977100) (lf 1657395038999380072) (lf 1657395038999380072)) (lf 3539287))) (node (node (node (lf 1122313) (lf 13086605328) (lf 1122313) (lf 1122313)) (node (lf 102816619602099) (lf 136347495284752) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426781003799) (lf 9150593966940080570422) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727732084845) (lf 127556905664586) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10035389081661512728584) (lf 878304192388087836) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11511308769138242404404) (lf 1134990677302951960) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1827031) (lf 9150593984532266614870) (lf 1827031) (lf 1827031)) (lf 3293449)) (node (node (lf 6107127827) (lf 1135006070465912884) (lf 6107127827) (lf 6107127827)) (node (lf 1597507) (lf 9150395794262824747036) (lf 1597507) (lf 1597507)) (node (lf 15638257865) (lf 103361878417468) (lf 15638257865) (lf 15638257865)) (lf 3473723)) (node (node (lf 6509830161) (lf 138551887888451) (lf 6509830161) (lf 6509830161)) (node (lf 42336231399437) (lf 1008926169741606958) (lf 42336231399437) (lf 42336231399437)) (node (lf 137455464243378) (lf 11945787412) (lf 137455464243378) (lf 137455464243378)) (lf 3309923))) (node (node (node (lf 5033271307) (lf 117660831105040) (lf 5033271307) (lf 5033271307)) (node (lf 64325255864371) (lf 1116992771199516688) (lf 64325255864371) (lf 64325255864371)) (node (lf 2040033) (lf 9298276008120105762874) (lf 2040033) (lf 2040033)) (node (lf 1056863) (lf 6936804527508742930474) (lf 1056863) (lf 1056863))) (node (node (lf 29139004465171) (lf 1135014318951071772) (lf 29139004465171) (lf 29139004465171)) (node (lf 32439015923739) (lf 837753097870065688) (lf 32439015923739) (lf 32439015923739)) (node (lf 942187) (lf 9396019212) (lf 942187) (lf 942187)) (lf 3326229)) (node (node (lf 15944730714125) (lf 1116992774085738550) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736550504384708614) (lf 1116978477548437532) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250155) (lf 1062977062656868447) (lf 16846250155) (lf 16846250155)) (lf 3227973)) (node (node (lf 10847144912192639614982) (lf 981902377450422358) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1695823) (lf 9297996781644673400884) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 127554489745446) (lf 8121147479) (lf 8121147479)) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p26390 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d963f8876482cf20240b347ab90121eaa3cbc8090f2d1b9640486e48e33205438c46bd902a1af23d6c8150f591a2641686888fbf20c434447dd90521a223edc82f0d111f6641586888faf209434445038fba140a38ec7db0a051c6e3ec85028e331f5c28147178fc2140a389c7df0a0506d638d81b48e171c640da47078e3a06d237ac71703691b3e38981b482cf1c1c0b340f38dea03ca007c6cf001d1b2e365800e8d8f1b1c00746c58d8a003a360c6c1001d1af635e800e89d7075426984eb0f96207438581590316206c32086690f92209c3ac828506090c261a58308860b0d2c182430786960c1a24dc4d50935118626b846088c7135c231440b89b2102a1dcc36507710ef61b283bc876f0d941db445986ce1162274c4d309d1139626984e489cf134c2734f4f83c23d3a7a3c3511e8d3cd61a88f349e37077c78d4f058d6a3c12792c5711e493c4e1b58f129e170dac7854ef186c23bc2781c34b1e050f3e1b583ce902f0d8c40b442189c210821e9c36b07a50f361b583cc87970dac1e5441b89c2106a20cc4e10831107e270841e85830d4c16042c586a60b12163c353058d0c661a8831886270d44189431186a20c42102c1f1040909be0fa826e84e707d4139439386d20e4a234c4df08d10afe1a982be85870d4c161427783ea09da138c1f504e109d60fa8274844f07cc113439186d20e421c6c36907190e3e1b4838e87a30dac1e844a589ba12921cac36907293bce1a98ef29ed304fc7b3c7cd0e07203c3814f658352061a38ac71503693d8e01c83729ec3042c7afcf2306e53d760758f408f7b1f4c3de474f901e1d3a7adc16d03353d662f98f5786e63d563c188069ea703a47a04f518dfa201a1cac05b0aa20e521b9c36106e53d3e26986b509d12a8e2188aa29e9b074c18f8f4b82b2062a7a4c1d50faa062c388c7790e213cf60f08f3c9e8f193c18944ed89a613b27a2c353024a0afa7a1c7cd101b203c4064f4186c200e40848f2306e53cee79d88fa9e7f05ac055819a9e7b134c35a84e91e0e0d6a79dc9c1063e267a18ac35106293ce60db81bf02a11cce2b7807d0a0608843f0854f8ed61cca2a5c54f0a961a7a12cc1ef04b13cde0f181509e6b193c18a4c79992a2e3418f8c789dd714dc022855b00ce1f9c36fc7c70dbd1cd677587349e6702e412245d38a7e174c155850303fe1b443f0431786a20c5a798c3510c9e0c5a797c6a30bd219a2796c5270ab53cae0f6807d04452bee293837295db01f41f086cc95c32bec5708aed17d60b745f84aed85a20b546064ae195f62bb457082d315c53ca635286688d9b0d942b886cd1e493c9e01b83709e4b07b404282228d7f0fa4295856f06c207b403e80370d7d1e0e3e387828dfb1f1c37e4f238f0a1bfe3b586fe8e5b1434287865a8ddf10dc0ef86b109a6169c1a780b905ee1f243e788270ff61c4c39a88250dde1fe4790824501ba037c2e185c5043214e4021807d005e15bc29182230e621cb43e388090d961f6c391800f0a0607fc08c8605036a1a240a98639062d3c862d3834f0172090a78fc6a50c7e163c33585c3103620743fa4f1d8d520d6278dc4d30d6210dc27543718a560dc277dc5291df51d0640a87409e33393c2948e5085630d341584f178db21df2782c3491e093c56019837084db00b4767826d05853c4e04683cc954710dc2158aa29e231db475ec8270e69062626984eb03123aee3e58eb5903a1c2a6ebc5c51dd61e826e8c64b0c92147a1e7c08d079d37366e88ebb1b9a3ad26e8cdd107be0f746eb4dd19d7a0fa46e84f0f83520372786c15b093937361f083dd1b993c2e04683d09e13134c0f08f0509d63c1e3ba87d18fa61f42782c1e106b93c0e323816506093be62818ef90b213c0614280e90215205e2a0804d06fd1b6640b86d89dff1edc41387009dfb1e1c3bd436d86c20db277dc6630b213be63f488150fad0dd61b083749def0dc42c88ef58efe1fb640487ec8e53198c2fa46c98d9220142fa46bf84461ca435f877b06e93bce30b812d05851e4e3c988150ef53bc6296803906e93bbe075810a9dcf07540da84e90e26209c3e446fb8fe21bea318c7050fa62042317c62f0c621a7a393c36b0b02025c1e7471f8ab63b9c38f441d89c21072368c6d10e4d3bb6392878f8f8e1e3a775c8270fe53ba640a87928f0f1afc3c34ee7902a1f8a707c56f0ada383a772c8150e511e563a187949dc715bc77147578da21d5a3d9c6c90f651f9629b837c8f13156c361c6c30fc91d1636487448e871b0c3c447218e42205c3a14ee38fd21642770c03300623792366c3bb0d9a1cc276fc5911dbb1e4c40a87e89db7205c3904799846238ea366c6cd0f313b6640a871e8eab1c7c40a87549daf20243964ed581c23b4e3e78ed18ff61bba767c129024e00b2765c123024200b2764c0b901bd1b563ac882710310d6e1a4835a8da7169c21886b109aa02e40ef84eb0f921f3c36a86d30f821bbc3fc849d01ba0f842e14afb95f63b2416d82cf15e13b2657d8c49059a2c5257dc2d905960b5c57d4ec783e2143c135820484f709ec7648ecb1c8509ee763828904f63882766c6910d1605b418a4ecb84fe385a764ce231d8f38cc1418e149d8b32bc21b8a989d870b5c16c88c686df0d841b74ec19d823b0c0178da09d87360c760c031006a360275fc1e106b1) (q (ReplayFast.packedGroup 6 0x19f604f84c1086e30c2220cc3514e611046188b5f181a074c7ca87750e1e0cb425d8c25014a06340ad84a71859110621b809f888229cc04f84cd184a1314618867d09723c6c61687c91d7a1b4c5fe816d1f9e3cc2369c64702ca1b4c5d140a38f861f2a04fcc3508823f6c61884c3184a12b4616863f09aa163c60686a914e607741a4895912ae2e8c05c85a70e8a170c051809f0ffa1fcc3ff86f11d7a1f5c3bb87c5048a17e429f835d008607dc16482a517e207fc1628725021e1b2c0af86ce9fb30d6c0c68fb78e1e1dd26e3c0bb01b911062208c351b8e30947db8fd7897a30c27dbca731fb22d7a6e3c441186a371c5af4f7f8d9a12726e3cba3098230c46068a7303a219f44ac89571efe0c7c7e98bfc888330345af8dc7013611026e3ca7303a23e543ba86f11fad110653981d11f2a1dd43e88fd118620cb4220867d1b8e02947db47458b1e3f7a363c113022209643a286c69f9b05647e64ffb82d205ac0164fcd864e3f327fcc2bb04e53fb6768870a8f471f0c3d144419fda12fc2204ff38fe6170a7f7c16d1e613fb67f68c35186229cc2208ba31fde3fcc6124ff781ba3fd676887cf1e353fce33e895912ae12e478d8c2d0dde2ff47f8c1650c8e1b4a7f7c4cd18693fb66188fdb94e62e8c60681df0cfa25644ab8f1b1efe1bbc7ed4feb87561e842044fe9875616b42044fe78bb61a7a7f2c5ad04853f8e3e884ec9fc300dc0544fdb86422ff2220cfdb08823f8425e8c349fc329cc5af8c25014a0744352858f17463f7e05c85a715f53f760ac831f03193e561968f949fb729cc5af8441184a30c47ecc0a503a23c6c3e78ed11faf037405c8ba29fab02e406e444188822d7a7e8c6a709d911062208a731862303433e895912ae3f4418f8fd517f93ece1968fb29fab2e8c7e9c6ef1e353f465398fb318613f3e10c8f2117453f3632083069f971aa47e4c35b0cd63e063f8876e8cfb3e04612867d086a29ca33eca730cfa0d1460681dd06363e1c7c08c25186a163c3b987f90d4a170c2d38ba29f033e04261867c9f8f07847bf4fb583c20c6c7bf4f6f9ede170a7c0cc31063629cc0ef8fa918193d9e2768f6702853c363588f0d1e3519f65398fb50cfa30c47c08435098230927c0cb5f03a20c6c6068f890eea1bc43878f81184a02947874f818cfa30c42608fb48cfb19f47c08b5e9f431acc7d04fc583523e927e1ced309d93f060e381509f7f191c1d5849c9f7b3dc40a14fbb9d9e0b127dcc0c508153ed661a8b5f063630341a38a7317460bdc7d98c311f6a10d47dbc4bb18493ed618d8fb31862169c05c8f890eda3af412282430ee61fe43ba86f103a61aa41a4895912ae3e847d385c50f8a163c2c3858d1e5614e40218c250e563b5c2208edb0e3a07fc31d86051a821f5a7d9c1d31f513ec632c84a49f5f05540c54fad8c123eae08f84629f5310dc7bf4f7b824a0b0a60dc5a51ef511062208c1a9f4f02e47d2c35b1f0a03727d1c5a71f433e247b985c29f1b163c352815b0c7e0eac3358f8d09391c5675a87149f3f19ac388c71110451c360c6870d01b93e760b2849c9f3704941624f999e1a13b2787cf0f03193e5e08b81429f2b1aa41ad4f938b4a10227c8c55107253e3e31f849c9f1b1dac410467d886e29ca2e3c3c3013117062e3867d0b813e2e0ea84ec9f13074c7c34f81863607547c04f878d660d6a7c2c6f10ee93e0e35a835a9f0330347bfc6b506b63df678384ec9ef702ec2044f799da2037a7bbc7f90b893dd60c68ebb09d93dce3bb87fe9ee31c143ba4f6f89da3db63e887fc9ed716b412247178dfe1c5a386ced10e193d663d987809e6718fc24d4f2787be3922005c10b001602a278ec7f10fb93c562748f0d8cd63c263f887ca9e033c6c76980de8a9f153c38b4ef78fae1f22773c6cf0f913b5636587129d9310dc76a8f1a9d7f06d43ed4afb81ba170c37987fe906314b47ac482f8c7e1f92416c0bb01bd20ae35384e890531d8c3ea466d8fe219b2413c6690a5219aa377c3510ddd1cce0f6873284db0d4c136482589a63b9a40ec3611ded174e0f585d2831307540c4481b86923c2240ac3e91e4d203e0198afa8d9b02143664809869e3cca402c3491e390dc61b083708ff70d8478a47e589aa3c323e9c3630fc91f1e01c8f0086bb0d241ae4243869e090a111c1ed044508860f68220877f0d941df47c583ba3b221bcc36306f10dfe1b1837e85670d3415941ff83d607fa0fec1eb03f909161a7824487770d941dd4247869e091a120c34f048109760f7825c84b707bc12d477986923afa1acc34906b10d5e1a4835686ab0d241aa445786ce115a1bdc36306f50df61b1837c88ab0d9c22a449d89aa1272204c4d90811126626a84988e0f1de438347778ef21dda3b1c7790ec51d4e3bc87528e7f1de439f46f38ef21bca0dac7d303691c3e3e9870e8f3f1f4c3cf47a78fa61e9a3b5c7d30f891bc63e986f08e0b1f4c382400f8ed6003a3b4c76b0ed11ba63b586e88dc31dac37047498ed61d22365c7c70d951b9e3e386e68f6b1f1c3da47f98ff61fe23d2c7fb0f491cee3fd873a8e97203c3a547b9901e1ee2079c81d01e51fc640e881a8f8720743e1479d903a1e723adc81d0eb51f5e41387d68d9f209c36747c1904e1f023dbc8270f6d1e8641387a08eb3209c3ac474d904e1d323f0c7f11009) (ReplayFast.packedGroup 6 0x14c1c74fc5886a02940e886a5065a3f147ec50a18cb205e418b4f91865a0c9c57f405b80b63e4283ccf430c4d41ce19c8f34a08b0ba41624d8b9b160a146c1502385ee413276fc58107a105260a681490395342e03f856d1a15351629b804506f91ca61468729030a201c37e8eee9a4b14e48014d0b87c20eea67ec3e906e930ee349868d0cf12ffe04a8097062d2fce30b902297d301fc2b683e11dbe0eea3dac22502ea0c423a3c7e104b61f1c19385f48d2f089c313457987ba342a249cf950d9e1db217cc1d31fb108de1ee856d0b21089e3bb88128117089c6928d3119fa08dc69384930536343c695828101d234c41b0844506a20d4c0458d2105f22e645f481f9042608448448d4b19d6203c7a0877d02621b0c17a861b0ab5022e695828106c241e42bc808b1a7635442b48d5707ba14ac2e7844503d61a5c34883530cc619e45d28ef903f22fca389c6af0c4e204c3bb835c8da31abc1ae4493846233f21cccb6718820c7c61d4237846e14b46ab42379a1e349411b8d4485431b443c2423784fa00e407484450542176412c90450e8d089e6ab8cfd214a35148508cfd044e09e46988d0f07321ca411b439980723d5a137c6bd0ded08de1188d2a844f0d441a9826f04e2038c011850f0b92145428382271a422ffc11b8199068d08de6ab8d451a62343c32e82371aa215bc1cc878309260f54778439986c211140f587ef100e1c4c2c885ef0a8214e41f1861b1a6e352c69f83990acd124e3da878308b23bc424983dd1e1634ea5ffcd571a8a34c46878d2b20e62ffc852c2351aa141ce34b8691046a19e25ffc03906a20a34331872917fe303c403831f20e5428e3bd8ed903f942866ab852d1a61427e1a0829ca13b143c2838566a0c700ec831509b8a5e159a394c5cd0e512b4616982dd15a1022e1a8808a95f7163c57d50758c4617ca832c015003a01da68ec015004602c22bcc3510af2022a222c4451a3a34c4104909a888b111469847958f2a0eea823c7310dce413a222d0751a96149c22283d51a3a41941ba877d0d86081c69b90471a4d111668e820b0889426e0198ceaa13330fc16a8c8aa12f3c5c1b9509580660dcc78b8064a1271e3c38950918fa6423e3c3908d8ef60dca845c6c90f19153e2b8854f1e49111622290899a96149c6984445888a3472843c74f0de94216286859ca10703c435e47e7822e4074318c631027d1cd681f8735101111166988d4b20ca34dc2228ceb041a349c82387e70f060dcc01c8d0ea08f411c3118d56888b14dc0228361101e1dec3c3837d07fe1e14370803300ca10bc2228d3ea1030114033504b8262412a2c5c58b0e3141fe022813b00cd022e0458226a0fb01f4053507b89de112a222c44708fa111283cc35120ef160404b8226981b30342ad507584163472839c6fd021541c62b883baa0df2cb4836cc5905a20b5464a506b8f661e3240dc6b5103541a626c80c50369419e51582d3145d41961a982058aa2016c102506380ee006c05850619f6e062a82fc53706f1417604285710779416e5d482d515a941662bb859ca0af08c414e50558e7e1f7a829c1091ea217ca828c31f17fd413e03e80a8a09b15bc7954b5596ae2d541908b60a097186c17a50498a6e0dfe022837ea08f14dc79650458f060dca821c547072541065f68ae505a2300281fc5a70b8540f61a586410fad3f6e0dd81c11fb540ee81d8c0106422fda81dc3250656318a81cc6b31f4b07747d24fe79fce32d42178a9c9fcf10dc2158a9a8bbb17747f350378c8219aa81ac4ef0885140e3d98502a067163c3324f098c7e1a9c0ea8fd1065e3c22818c091010e0ff27fec1df01763ff427647b7808600cc0338f1706dd1c162ff81170d5a076c09f87010e061c143db87cd1022118c276862b06ee108c2aa83a69f0b3e141ae502f82b21904182502d867a3cc2230c1170bfe1182815c75b0fb940a6124829a985b0c9c61650279d9e00b413082c2a04b0b5408a86010565408e0968468a04318fc7cc501f83b6050a80ec5ff0c4d406e0b4819a9ecf1ab40ed8f66a03305b419b819aa02f076419586a905ae0d627e4c6a90c7e3f2280ac35102da072a809c16d062d32de54f842f196d3fe67638ff899b3404c21b842f19b1404e55a842b1559171e06385c69f9f047c7e75011886e33227f7c3071f3b1d6c3b747ff8ffe0dd219fc33f1fdd3e0e0f08f829553191c7ce47378e6e2ad42188aa88e6f10dc21a8cd486133c8439b8308a01f077479086b31d7a1db41ae500d83a21a9405287449fe71f5c7f94f0f83a21bc43878f0ea01702940e890078866401a804c0bb03a210b4803cfd1200b3b4c06e4751823e18240da875105613fb67f680dc9dcf134c08b8ee709d9400e02181fea003040c0e7818a9fff18fc3354c319862062a7fec4090f4b1e943e74fdb815e066a7ebc24b1e053c2678486688ea70ac43a987de9f331a9c7cc4fcf8c120ac27dec7c909d93ebe08f86091d7d3e7e02f80de986b1c440c64c318e1e1d8239bc75b0e6d30b60ac86411f3e0632612c7030de93036361871a97fb05741824bf1814e2e8e374878496bf088c0218a738d961cc24acc0ff1f5d1ffe2ad84418d861df204fc4410ffe309404f8431097e30c24abcfbd06b91ffe26484408da71c0c33ec77106b911062208a73013e19f461284331fad))) (q (q (ReplayFast.packedGroup 6 0xb6457251b185b2314a8d7c52f0a8546b62959132a3572cfc1968ba4a3530ca41958b50811305643a840878112021c0e551a784963f3a8d2c11f1049468e12f9073234306fc161515183e607d44db9151130d467e8c089648dab1b5481b519d821e0b1a8cdc15b03691c4631f815b0e2120960ad8824a3331ef43ba514d822a18048a6519791520b544b35195844e1de28c9c1d306520d62316c2e50c5946460ef842d09d9458616c9160a31f143c28a85b2a2bb040c19481cf06b21dc43ba87030e1e4572388c18b0e223cba318c1150c0218c28c6c2d7013d462e2128fe8a2b71a9c081917e8deb456c37a51878d2a1a641359187058d1a5e16e90170bd21a5a7ffc6a31ffd46262ff903c9fff07547ff5187837e0c628c2c16d066e460e12f8314a30307c40fa82c09fff0cbc7ff517f839e13a43e687cb0e063ad48aed15d027d3ffe2f48fff09d145f640c8668986340bc19381591861150e2a18566a20316c48804497892e102289fc2d721d707648755135822a076c166913ea1d7040c19490ea9ef71a3c34c82f10c6d19ee16991348c5b098c7bd46298c5a19ec314517b83aa291289bc1e1065244da7ffc7cd0f9620343f886270d023cba7b4c1db022a3da278ecf1d1ffd45e602f8377074d45d640687f10bd245d2318c6310c4d40ae26a902aa2ef1ab42764f699ed2139a0c7c1d7020602940c74ef384be3bca096c12d058d063e197818ea0570d348154f499e9213b28b9cdeb22e639c2877d0ef00c945d633386810c4d376613b82989bab37543118dd8a2e70a1470e517184be0a6a77fceff028545be196913aa2db097c839516b837e0b1a8b4c11522291b0636c86c088c717fc23151678d6213928b2c395074d43a630082d50c553096612813e82830764081832921d20502336c66d0edd458e32f87d6a2c30ca489d515f81d6115a769c12d0589036676980d8986b074c3e1c32d1009067e3e1876e828b056c61a8ffe828305140cf8140a2bb069c0c5515b8e9e44520c7d11f1d76063a275c6a709d51106796844106d9456658c8c8105ba32c28abc469092145561428ddca2a7393c6da83df1cc144b68968e4f07ca36d28a8c1790631453e02191329b17362c6ce5079844e18aa362c5e920f213b20b3c1670d894536381874f101a445409f82850c4d452e35185e90c4d452630081151d7d451e35681db09d945161428df285430a84891514382061f9a40bc63f0fad1e3e392878f102d44e61f08408a257078489c4013802644aa8a0c0311b21200605f8800a27f040c89ecf6909d944ee7a78f070ef144e635a91379efa1de2861d0c309d944d6300862aa26700cc0328f179e2e1fea898cf4309d944be8978e4707c236aa897c3e907ba36ba896c3e307ce36aa895c01b00ed0e460298390a253173c074825aa24f03a4879510d9016189a3ffc5270ffd153e1b2854e8ea3135c3a84ee783b63b9a136c51b04d92076295881ca0eb149483a4ffd83ba4432394c5290e513fe62168ffc8e6b169c39a405780ae3fe2806c43520193e8e3598fa29f4f07747d344eb864a13aa888c543222144960ea84e89fef077c7fb50bd806e42f2891c5271ec508de2958236a0d30d3c8344fe9818a3fa27dfc1651f7d44860ee8fd49f53077c7d4510f8252443a822c125208940be193902e9f2b074c7ca511f83aa3f4240ac3611029203e1b0880e8ef31ad43bc511da23a447c4d0831f11f9447e190832d11b944764c389c3064e238288dc5270ff5088603e856f04414466296837287870f0c063841aa22f150c2a2869ea22b180415847a589da1e94205511385163672888c5730a5e147a02ac0550395443e10082c4a21b0d547888808a21714e40fe51098bba09d245dc1d9027d22e645c88bb0a3d441e0e981dd03b22892882cbe301722ad2881c31d063e2d72880c5af0a3d3fde05c84371fed43fe05d842f0b4a102a250c09509420f4287ec5a5215d43ee0ad90f983aa06327eec1d31fb943de16982d1167543d6356901c875b0d8c3c38719075a3512879c5cf04b143c61fc8446a0ff00c483f50db89be138486d50dd89be138486e50ef8dc21e42764c1df1d9143b616b90eb827e43a67b88358a1cf110479650e58f0a1ba483e50e382fa197426750e188024322867d0cf06e9437e29c804303f9437629c853721b7347c1ca8d38a1b3078435a835d1e0e3d3a86bc4db09be0e840a78490a1ab1e9c2044fd989be13847ec48038f12200a869c4db09c21122117c22f1a4543467b685c2a19f1e1437480a89747413c5d18370a19b00ec03b50cb8c4a20343ec50c9809a15041be50c78b9a3d4477747978d8a1e5c68550c5874e1242861cf430c551ec608b81db0d4e3da4274400387ba15b43d887b30f2e1e041de800306e143063bd836ca17f010c35e46c98d921e0285ec3df06e93c4e26e84e107ea3c4a853c4dd09c2025c2c083d2880b0fcc85340c388ba116c20384051d7d02fe05f80c30d793d467a885f4a1770b0c16282630406147a7f2c0c51fc93f661ce8fd8a1730754856d0ad09d942de07585cd1da942d637286daa1671acc2d281dd085e42c67bb835ca15f1ac421b8f1b215b3db42e2502b8c8e40ac7eb50ab8d660d5a7bbcf770ee542a67c086688e8f173c07483730ef61e143c087410dfe1d1a853c4dd09c242962bb83ca9fb3) (ReplayFast.packedGroup 6 0x12bc1b5847108de11b425887af08aa1ecc3c087931a22356426984230b3a274c1e28d7f1a360f8c77843c58ace150c30883c48f5f11b42378471079e0e441b587931a22108c6bd87af0ace150c1e2c54707891ebe26989d30c210f3e6888391093e12bc1e787af07c60f9468684b10b39127e24f846b096211b42378cf88c231514308851e99f3338c3c98d651a22134435d9234878b48e48ab43918a1a15dc3d583c5078e0e443d783e31a651ebe26c84d308d6333a1c8c7931ab2136426b8d7f1afa359c29684550f5e1d0c7ac800100660dec67c8d6f074a0e423d5c4d509a611ac2368cc28f2716f43c9478b8f561e2a3c9cd331aa61e4c01b823519fd1e4e6ac852524950ee601b83b90f260dd23c6c78d0f66115283ac28b20e934466888d3299bb135426b84d3197611f466e4d119ab214846a38f59007234421dcc4d909aa0ee2925cd471eb30dcc7ac84548bb300ec2ec44558b9a135426b8454811b0234016524989aa135c2e683711eb211521dbc4d909aa15b41db505f89b2135c82f43b980fe0ee2923c04506f5176604680b082bb3b94041822302ba1af212cc5d904b10ef62b683bc985310dc2178c288deb039c07280e90de93b7e1a9860f0d3d025e04b8edea48b37941428e18a48717741385241839e0744519422783ba1abc113835c9ed703147b5460d85ba4362305c60d0c16147a91fc5a7101147ae2c991eaa47b169421785c29f0b07747c2523b8bfe18aa176c2ed1f3548e60e3841e9f0b3e1406f4463822e118a7b8cf7124113c1616e8f04a2ab36841428da49c0b45547024ba387d22e8a0a0c2d7028148de2a6869ea46b445c2b351f5a07647d2919ca67085e304a918c1dd244548b60ee835aa3eb323418e8c74a0ab13641a785ad20aa09128e2cf8501b941e60928150821b10bc81c4107a0f20d72002c10d000a041a85cc6b1217131fe63f91c4a3a3332c644832d17091ca601a872880af03d402b5197844a48b28b4c585232d3ee635691d09da7075c8fa4dcf85aa45a26e6c5ad1f7118b6309862c9b97185c76940c389b2030a1d6c53707591d1621a87448d8f04543634dc38cee0a721f3cdcd1b9e0f8c1f383d91b9536fe6e1923107c60f9c6df52319b820fa47464dc39d2e3a3c1f28dc2a1cb1ab42744eb787b23a2a6e9d0e506e9373e6e783db07ca3ada6e7cdcf07ae374a917c43121a136be6d883d71b5d487e90f8da8a45b05d48f8522b807237a27abc52d00723d5c2fb522983a64882868c6b121a2459a913c31f18ed16fe2df9208a44b0d0c14e5221a44248227b9c3e9103916fe7b985bea4473e1c910cf73240d41c60429070a43f38d41ef8e38a43b013476a4f4181d614b47a0521b8a5a39c290cc043008a37ea90bc52b0a4e39ba90ace6907ba3972909c3e3235948462e685f498df0c7c63750ad8d6242b257bc2d315ed39f602280431cf9483e01c8830a32f14ac78c4dd99bb2465a906cc81086232227bbc6b31eee3e22905c39f042d31be0ac82f898870b546214b6b82b60564637463185aa18c255ecabd16d546d60ec82dd2411465e8db91b4957b0b7455e50f783c207644604c3da1ee30f416e8af8972b465c5ca52098d660d728e9c2d305ba2bd28cbd1d305ba465a903c6b30b853db68b385c19eda17028e7c6b11edd16fe35985bea3273dcc7c350bb85c6460485d4dd9a36e07640e98ac898ff31fc190832d16e531fe63e831f17252dae5b582d11595317e3ce87ca9053447c4148fcc987b43dc62f4b07960e0b4461e4b95a39e231a5bacb9506420cb45ba4b95972a0c7c63f4c619bb20a7259ecb3d05a23182336c32b0cda464a362c6ad0d8944c6356913121e92a5e5408a96a40b15ec20783caa40744540d383049eeb077c7ba4fbf833e3efa900c32518c9435686a87749eeb02947ba51ff952e0cbc53251fd8eb640ba773c15b1dcd47de02681fe950347dc5228327150147ee16d915aa3f3163c81b46d58daa3f325c0c323064a2e02521c329063a290a8e8c6af23a11c461978710a3ef0c841968a42844f089c80e51f583b2073c52251f38ae616728f8c335062d47be5e38b9b064a2ec28f6c1e109d9091e10c8246a3d7165c28f51e98fe2199289bc6b5226d430e35685ff2185479e2188a8aa3b3476458551e5a3ca28ee51d8a9505b628ba51dc2d705b228ea8f2c09f14ca0b745144b9785b20b4c5cb51e385962eba6ecc3351bb147863eb865f0c49468634a8699066a419e12f91a1062929fe53f906705ba0b5453b4a7f952a28ec1688a7ea3bf1a9c3d24a4d949a0cac1968a40949b29341948a7487130e2402e51358d6244d28eec017004a02c28edc38300b9476616d8c00a3af15bc40e51d5886e2a8257fc341033502261a68088957b2b041698abc95df2bfc1698aeea3a7465c169889ca3a31a8c65351cf93820b444c051cd8646318a8e5c263052d47261128098a38f1abc1ac51c596fa319c1938ca6a38347045c791c386422dc28e0d16f063e31ea8dfc32116dd46f676c8d24a377163c7cc51b99bda0a1470f51b783c207540ed8ac0a313443c8134ec389ae4622008c01f003600441008ecf00b9313e58f82dd199124fe08b8115189d09b6887826c915322a4761809f05ba2262454c93f13820b6c4544b77863a0ca41958b76a36b2c4c0e78b7ca1d7045c87551b385ba)) (q (ReplayFast.packedGroup 6 0x259e0ef80dc88bf259c22f88e30992163c4d749b583be4014276496792ce26d44de49b98b4e473a4dac9130b4e21bc4c4c1df086e473a4b3c45f097e238a22fd25908be12ec4de445f936a117c4e086a312ce244c1a7836b09a6075427487c90fa21f6c81e8988936b169c489445fa4be496c4de86a724ba26e431f815b08de26d40ea84d312260d3c27488250f921f0424d845f24c3169c3eb525f922602e4437525d895e496292dc4bb24b326bc489900d10dd495e0ef91ce8e2b04541a687152001228645f8003114149561b5898d00062742929c369022a045c928c97d249f2fcc502524d91b62fcc47747e58b4a473a3d1cf930f461f92925c0a516d9259e1b486010bfe259c5f989b4a48b097c14b5239864e40da4c4c9890c7e000c4dc52358d2a108266fc25f19bd19fe296867ea2a710c42c791cea02b078c80a512fa25e454a828c32d16a92dde5aa8b7720a148765bc8c8d1052318a90dcf9d18690a0e90d8def0506377a90dc281051a388290bc6730cde1a7a901c3f3083947ee19386d4a3f30cec7ad51c982ea47227a4c1d51e91471e19090369aeb0fa41ef8d74a34b07547cc519b8d6e18da8bed2451ca115ce2b985750d3d45de08a82d5203d3eae19791fa9cc316642ca851e9c8f391c72783d71cc1391e1f183d91c8d3bfe30481171dfe3eaa749c3dd1d2545d604780910b050f2606383c8a2af485c72785231c9913ae21b84ea98d70cbc6354bf1902a00dc5f8425b8b9e096a879cda707ca38aa873c18101ce042a1e4c3c9083942f61f990588147056c05150878862473a7afc1df22ed185e21a903e800b3d7c002412d8c2e04b2823d0e722353b76823904c88a301141b387870d7a1144824458b8a5217342c59210877b02ec0e9834909b24824859877523360ef2176c60f05d90ef63b987f90eea1e9c37886b303ba48f42d280bb0a46102406e856d013a164476e83bca0d704548438dcea0a707440528fde9fdf0c7c7c44fed85a248825b6c159064e0632051c1d509ce028c24d4b5596aa2ddc5c08b6c9f6314bc2ce4f818e8207ac2e780e90e321af40fd90f29eeb092c7404f598bba09da57dc6a515f53c9e283859c834310bc91140e18b9a03ac82940db81b606840704f0b869a04543834f078bce16343324315837e0c5272ec6a902b60be2086c0bb0219127627680a3093935fe18f8f8902b23fba6b9c681060935be1cb84209adb1ab48d24d6788663dd26b2c6a523f135860218d478a4e425268dc4370b823c6a24fc325093d34463588fe29a13169c85748b5935e26ac01648b1916a22c40164ce399c646345964ce385b20b7457346d383b21b4a12cc3d519c632d2078c0f104b10f6e1ed8f271cb90f6e1ed83e51c8d33e62bb83d099ef15742b0851e99e7149c90d4cef87ca0fa47344ce38a2e14242ce4cdf8c1e0b0a669c261057d32ee7fd819a996b13bc1f3440d881a0e5c1f89034966f0c9c6324ab383b2077451c482383c211d23d9d1eb0cf11ebe2b785908f5707b403e86bc8f2707ac90e478d97e21fea3c5cefd0fa519fe85e8f552421194621884e68c231aa416c88050ee245d43b745438b9a116224fc5e90c821a8c12582cf22fa1d343ac920288eb3c6c783920888ab02e47f6438d8a8e0e320b9c17702e5023601d808c887319a47c091c6879f2e1458f810318310f16411877706b50e4621a8a9c82e705cc01643878382105c25243799d6a1dbc7ca41a58832106c34c81c708d1041e0e084a4800705e47d8400187221364269800306f200042588cda80030e443c984d709a6000408383ce800311bc2118d1100020e4423683790006134c0d2841906d20e1c2588a1c834b0de41c8800300021e4c68884d109a61a3c34a869d246a12bc25883c519ad000e1c884d509a606942368cc30722069423684d909a632d42118d1100020e440d2846d09a6000c20c836913a60e1a001cd1100020694236865d0f26356426a84d10d1e1a5434e846f246a35cc6bd84af08aa35948f980031afd069626b84d3072206941e7c4d709a632f41c8c47d07210f166b983d71ac90e4623584a707890e1e20c841d070e0704252837b8ca2195428f41a58f26041e2428483166e337c26b84d3193e1a140d2867f020d0de63d58cdc820f0b7408340019a8e35643c98391087211d41d283790f1a00021bccd61079e33ca000c4d909ae0de41bd84f9000201147ac8cee88eb10e426c84d71ada35ec6b2852d1eb21154000906b06f510e61ce839b19ee35946bd83cf80660f2e2968f5887230e4426b84d30796129c65e43cb87220f1626a84d719750e463c98d1109aa1344269842307220f141e7854308720f2c1e8809108da35946718475083e127c2798cc288eb135426884d30d1e1a5491a8475198510e61e7879309b2135c26983d507ea3594681861107360e946b08cef01aa011421c878b06f518461e284d509a611ac6614543879e0f141c887931a22070404a83d107a60fd46b2861108461ebc23a85430ace151c20f47af89aa134c66146119a0613542698473074a33bc06a8ab2893f119c20b81ca879f356429683c507220f3c1ea83f51a8e11543d987811de20dd401b8cfa879f13542698f0b079e34241f2846b19a50f3e29684550f661e041e783e5006e0dd21e7c52d19f600e47ac43c588d60f3c6ac8391093e) (ReplayFast.packedGroup 6 0x11a623489308a07499489d8a1a88d311a41da850308bd10e619585e90d461a5c0ec86810871140e35188970d2e17fc300927688d30ed4238848108d224c422f85e90d460cac490892d232a4072234c931084b0b6422f43b5800e0ed42428940876b001c44c845f000e027c16e83b521b225521dac00708fa25021d6c4bf11ad0ad628d85090a2e14441b485ff0c0222e45f9889c800f001c2408007056a0eb422f82ef090a276486c8f3d05a60c844b5898d075f0cd492243ad800e0de624289e0856b001c006c48513a9001e003800d056a23dc1bc84b314210de600382b514360dfc00688f7143e1a8c264837913e10dfe1b485ff0c0249421bcc63f09aa163c934926f0fae1fcc496861711110ad623e800d24c5096e44680b9126109661a4845e8363135c26a8a0081630d3c48a400d800e003450f847d13c10036003800d0162230c50d89f11112051493481b1095e28420d8c6a3039e494c937836909aa18fc0ad81b522921f6c4be85ff249d051605c892c8163003423e9266801b001c006845f065a074c1b5847d016209640a28585196a026c0c6815b24a9051692a832d0d52074c1b581b1028909661bc845e83fb0dac45040b1800e003422f86a907aa05f4013801906d607f43878821247216140588cb483fb001c006845f06d63f740d8c09b04b1003622f832d0d52074c0be88c314360b741ac87750e1e00344cd924b111100361ea836b0006133a003d275001a001a0d5c0b9110505861938f4a801b1a9c0ea84e90faa1ddc9384007a4ea1a9c0038893096622fc31f88c709a6146c28485170a22225c1a788ad08da22e442b85ff03be13a493087c8800f49d400388fb096628540068a0908da2762006c1db0d4e13a43e48117001a1a1c304898103b6134c498888d01721b3c0b2899f066e45c2006c6a709d218fc3e484d312620d3c4c287d6800f076c93a86a7000e1c0c3e684e8800f076c93a86a704f20d7c1b4836b02c22fcc93d81fd099212cc27487cd0f9220343e080070bf617f42ff884913ce280400686290bce06c480f813f006206ac37b86fb0f0e1c643c083af06e60dfc75941ab82163bbc0af8f32801b0da45f985ff13ce1a040ed86a709d21f2c3f8861d2065001e0ed86a709d21f3440687b906d22fcc1b5862b0356001c00681eb03de212c4248845022e1ec4231901f02161bdc37d87870f02351440783ab1d0e39ec15a8e8a83571a9c0ed84e90f9a203431385e70bc218ac3e487c10f720d7c0d586830a6a06c480f813f0062096c23089e714023ccc24c80e7075e1c5c085425b806214d40758eef0dee1e1c3d6871908ae16a46a2846283630d7c0d381170222279c5008f331f1e115c1d7850283571a9c0ed84e90f9a203431586270f921f043dc87d109a606ac1da825b028606c408b83ac876b076c35384e90f92134c09f87b103620eb640b8a0083571184500863f1e6606ac3ed425b806217843e687b90fa20d7c1b580eb1dde1bdc37d87870f5a1e042a18457101e18fc23187db008a35146b183b30d7907f60ed86a709c60d7c1b48837249a23bc08b901f027e017c018849109d21f343e487b9101a1e842318461217e189c3158537008a03ac2f38eef0aaa1bdc1d387870f5a1c6435e84230fa6150c1da80bf0b5210220b0cb9503b61a9c269835f06d213a43e687c9101a05843e091770286236c41f810f034e06c408b8111099212cc4ba896f12f211a431f8f8f1e6617e43eb83af217e189c315853508ae179c281416183b61a9c269827906be1d3c0b090bf03fa04543008dcf21d2409409f862703de03a42928539008600c477786f71db21d0438c84e92216096c3e485ab207907f63538161217e1ee40ed827906be236c41f84c909d225bc3e5879d03fa03ac018810b0dee1bec37e87870f5a1e04403845708c643d491d85372246179c6a2858b075a10941f550bf8ba2178431341fd8f6242fa0b0c74f0f72076c13c846102c204fc08a90be82c3076c35384d3006213a43e487d503fa039c08586f70e82058493e816504b642fe4ba846d12d5096e3008dcf04b6189a0b0c35f06d6000c25988df106e236c0b090bf204907f63e0803106d63ccc93e80030966237c92688db207a18ac6e78f0b204a08fc29a80e9007e07f408586fd0e4949f6500846d13a149d64658a2303b61ab427487d50eee49d2437c369022e0454437527b85ba117a93cc6ad06d2189c87a860110dd49de1b4890717e62482926c3690bfe180492652759e0a117a8f4d1e90f9506862d281a0916f106445b5273865a3972938cf9508bd49be1a7892ca4db2844001899aa4d71acc2e252698b4e24b248dc0b91235499e25d89c89163131c4585265897e23ea931c4bf11cd3a9e1ef8ea69f6f0cb48008fb7202d19963548664a0a710d482950878b4e421a830d0612459497e0528ff6a4bb1dd47ca525b83a6056c0c552598c7e1aa433451f7869e240a7cecf9d205d07160e2869ea0a3183c16050059db2238a78bc6c906d92dde0b68310941b12fc4aa40d98866077c06c84e6935f26bc48149c5a0a22dda4dec6a7104926be05c8862862b097c16082bf0d260c524c2c5a71261244e78b806691c715048fb486f930a2fcc506445f88be40144de445f90de244c7fb886f08be271426384cb135e0294471500588be12f44e249c18172)))) (q (q (ReplayFast.packedGroup 6 0x5e40b143b583ea07cc19c8f46875b073c817876106d71f4441543698e9e0d7e8148dce856b1aa48548356848f0cac5c741fd864e303a0d8c1d503a60744549416383ea07cc32c8318827b074c0e8886c80571acc8584021886a109c51a400783b23dc445d40038006001c23f848313aa21cc0ef847508bd000e00181b1115a121c0034003800e120c00140198b4e1132001c00306d20ad40fe8bf3003226344398915139e091c0eb80b909ae045c36786eb02c6275401580de8033245400c81f7026e04f41b481fd17e6000c15a898d10e6273c26b8020848f05940ac89d10966239a010c0b90b4e091439e87d1036a3c6c0b2815913aa274425688e68033001c0108019026201dc1648873122a085c2aa8d0908fe27520fec45f05a225aa001c45f05a2000c4b581b18906001a001c45f05ae000c4318003000e0dac164836919be071c0d891a1084221ea0d8c0070592117c1da800308fe001c12f905103ee337c0df810f0c1e468c1a482f710be22242d681fd1e9e216c3e483371d7a091c188400388720ed422f82d705920ebc001416388fe001a001c9030d66001c1a481d906d6000c1b48bf3036216b44a58117092e253c1d6815b02be058c46b835f1fca1cf43e884e486bf0bdc1af87cf09cb4644506435f8b5a20f41af8ed1097e25547fc842d1e4a1f14398806100c61b2a1d6c5ad06d6000c4a781d906921b3c38587c90eda1cec8c8922d0486255418d82191e62258421283ac892f054c0df870b04b61cec226c1f7048910e61da845f05ae0b241b5800306d22fcc0d881d906920ebc481894b128e045c359844d02a60704367841b0f9210e2226c007089a071c12d81f7000e124c39e87d11e36255424489408873108c21c44938b4e0912226c36906d610842cf86950d66113439e8775048648b410c831b062d1136359836b06d2106c21187d1087347b44aa843f128110961a4815b09250ed622f82d705a20b241da842501660da41b580b90176240c226891c884b0ed405982c906d20dac212885f10c610e4226d1a1084110e600380c508fe27ea212c3b50592001c30780b306d20dac42f88631e7a031418d887b246a419a1dac9070172219a0fec891137a07f212dc60f05890966019891283fb0dac441800310d506ae31e863b0e35069630082d30c4d02c62d38ff2804f1b04033400d83b24822003c45f001a109450d888d12623c6c006888d084a286c00380b1063621441af86ee800f00340038027097a286a013c00d04b6223421b8349001a009c4638007096228541b486b522562e545f984cb14123b9c47d40b1801a001c2658f3a804f003424289d8801b009c242802708e200344e7402786d207f45f98425004e001c258836b04b206ac0d286ad09a63f9c1da88730f92077c45689d1016225ac4e587a1022a18042d280bb0d9e125c3eb43b5a28e3d7c42b437983b644f20d5c259084a06ac003425988da07f62128027001a001c26389e7099623bc490925f10fd051621587e4804f0034502846d13a900360038027097a051400641ab898e112a0a2c027000e05140d584c7139221cc7af87cf1da2245422f9121014a132c47341ab890a009a0a2c485005710dc4394027800e0ed40a284251186224c0158021004e006442b81fd035610cc45841fd805600840138019014a22c20d5c857112606ac3e78ed103aa3f5444b41ab8d5a44920a2c3b5000e12c40a288f3039e06ac3e484b1097a439450841ab800e12c41da814511e6073c21c811709ae1d340d58925069e1b3c0a98159132e45b4839897904920b5488a41ab800e12c40a281ab1249051612c8007022e0ed426b845f03fa0d2416e84bd11ee22240ad8145036a1dd4904425988720ed41bc8259000d0ad61a5834f121509660ed86ad022e135c26390e50f9a1ee4231844d056a0964211836906d602cc201841b13ca10cc43d444d8f9a1d3c3e4885b089a139436780b9119d13960a9816511be41cc8b682491b9e236a226c34f119d0ad60ed90e50f9a1ee4230844f089a1ab408b815b056a096612c8824856b076c87287cd0f72118c263865d09ca20cc93d804903b6045c1af82b52262430c080852508d220042fa44e583b643943e687b908c601243e78ed10d5a197448d80bb014a0624272913108d2430a272c13b01b511a6292908b0fa510e608b83b506f2001c25891f711ae253c21289550d5a26bc4124425897a001a1dac4cb000d0de61bc8007099612f444988c322c2117a1bcc11705b617fc003845f0d5e076487583790cfa0b6c381880d027e0a34313437983b21abc16d83590eea1f4426584bd1e9e23da15ac1db027e1c0c3e690e483fb073c0eb885a800f07f4003896114460ad446582db08be1abc8ae88ff03b20b6c43784bf143e44ec87287cd0e06203409f828d24f10ad61bc81fd876a11a40fe847109020ad422f832b1e790dfe19582d90ef10ad61a78a1b140a0dfc35184d724d20ad4405842522950ad61b587d7207a18fc93641fd88d20d3c1da80070a36142428b8511115210e446382b50d46452c40584e5118611ac45c84d70b4e1f5c81e81fc89cb0ad48a588110fa2202c351834f06d20dac2698fff112612cc45f863f0fae13942cf85ad084622da21cc45f0b16001c1da88a9065610e4281458b800e0ed4454845f0d5245720fec63f03f9) (q (ReplayFast.packedGroup 6 0x6d444d8969022e11dc4b9467d83f602e43b68775069e07d40f88519000210dc3eb81b50bf2043c163897f12d225ec2ff847312e5180e0fd81f503e221942d3812d0f86140c43e88691d86222a29fc50b0d520674164835d01da1dc412e853f10aa180c17883691115180e3ba870f0a16145c430883310d212b480088588a7f0d743b681fb069e1464000883f0fad09762d381fa81db07ec2d381f503e6054c18881ad03521db475e850b0d520674109821103f60d3c12282430fae14fc33e87790c12180c12e80ec8e43258c281899c81db07d46c78e1720061c84076425d8642145c171896281db0bfc076825c8ef31db475e81a903f6090c0fa81f302a60c4443e89930ef2146233ec76d1d7a06a40fd824303ea07cc0a983110d0e19f443446878eda3af40d481fb048607d40f981530622146421b86870ef211cc4c5477986420bfc6cf8e8301aa16f46de82351d091a1e0fa81f302a60c444cc867d86420bfc70b45198ee61fe43ba86f103f607cc90387172241142e0ce81f50a1614640f9886d0cfa1a1c0a98311130e05640b288e1136e20dc11c84b70b391a1e0ce867d0d4a07ec2d3886d017219ac1a781f503e21a1c4b2812d0a060ba44d989bf114a135c2ff81171d7d1a1e0ce867d0d4a07ec2d3886d017219ac1a7868712760bbc17888a5137e452426984d7137626cc23989a48d0f21b4335882d11c21a1c1978779097626ea416c4ad130e0c9441948258ff240fa33ec86d027a075c47088a5095a0ba417782f3130e259449d849f137d0676424819d109519ae31c863f0c824542154c4b3136d0676154819d109207ec0fa81f103e61aa428b882510c225240ee922d09ae169c3ba876d1d7a19f40a9885d06220b0433589368cfb07ec43080b9069e07d40f8885b0cfa06d22e9c7590b4e1904182903d043a199c2c685d285532124412895c833b21240fa81f103e604b442888570552054c188819d12ba260c4d0831d105906760fa884903e204b4428885705520674354851706b61db4412885d9d7a07d40f98153062207ec1a78861126a24dc79085a70c820bfc3eb8809054a3a0242bc8570a2e34b242bc4d509a625744c18a1d142e0b2c25f8163223a3572154c85103ea07c4096884903f60d3c0f9885712ba223c4c185a70d66077416592090eea1db441f82a90fae0c7431c83131341215e42881f503e204b4424851710ae074c7ca87750eda3af413d885a855307ec1a781f503e207cc1658e811cea39fc154823b0369216e0fd834f03ea218449a80b90b4e06d412282a905463a0242bc84910a2145c35481f503e204b40fd827b10c224d4469922d0b4e12b43b6883f207a24da28bc32b0a2d2146424884b904a24ea424c1f5052921163b681fb069e169c35987d7107e182443e483f8eda3af43ba834f01720774404883d855e06d241dc6a9245a3e5442c48378d4a07ec04d80af0e8a26aa360c3050d820c1a419c1f50496385a416c2cb1ee920960fa827a8a2f145c256832b065a234a281c1f503e2140a403d0f71376076c4524805886223a2400c47d13b91f0e0fa81f103e60c4c188869322d51ec62c282388ef307ec0f98f0d1fee1c5e2c286f7813608e2360c21d0ba51a1e285851903e616748ee82388cfb043c15f466b8bf240f231ec7f91da207c42d2882d0b8a017c315c555042d125e0f8849686030c0415482ab1d7d18a62fc82c68c4f02ec7c2458b8b16221a303c437085e27e22fece1b1c5609f46f445e791ea0c7c4cc45ab90da21a418f88588b533ea47e3858b885621e228dc1dd2411145e49d895d064224da255c1f304720c6c28484ab0a2221e4447885910da16942c78fa08a23144447588fd11c2163c0d0c1dd0341144605281d10a22169405d810d15f6270a288c9fd1f8a26c2284c31b0a2e0cf428d8509014a074428889fd13ee39744d8451b90f2223c4408f8d10b1145e28b8879110221644368869027a3efc7c345178a1202940e88511136226443598c6e8a23169405d810d01ba26dc7f586ea8a1323ac47888e10b4a02ec1d581dd21aa3e1a272c3212459117e213843510f1113619086411f9507ee0fa81fb0566242422f88cd068a133448c844d05362402226c44d121e0c742628929086244aa226c1f505921444226445f83f607d422f834305350d662c5835888bf07ec4878901065212f422f8928856707d40f9833d1e8d07ee48789330a1223340e9832d03f6240427287750eda1c3c3ac85171246058c4848347205e0acc1428e428a2f243c0e984e50ede1fc43ba870f0ee21d3c288832d03e2056c31f92591e5e3edc0c5892f112a0a14176847b120a3f3c48f41fb83ea07ec14d42b39e9a243a0fdc9330a12233428b83351212146c0fd82ef112907ee0fd82e3120907ee48781d30f861db43ac8fcd205e19040ac876f0fe21dd438787710e9e0cb4359883b03d2094c12a81150b5204040c6866b104e01f411087330e62181c36581fb056516a648781d30f86162e3ba870f1e99146e0fa82988a2f07d416482988a23243c0f882d705b20b2c44a892f05da2412284c933121e12b4484832110ba12fc7d489288a070bac82844e5921e0cac0fa81f1100a405c16482cb112a3d1448244ad83ea07cc19d8b76892f0bcc2b2821688eb10c47e3445f9f522172226c297120110e66b982b082c7) (ReplayFast.packedGroup 6 0x14fa2d6c2f70052007c01280170b5a26ec25d88b48a7f174429f45ad83f602e435285a701ae0c6c0f49231207248b42c3809d01421dd43b6870f0de21e9c75e89590f8a3c8412280431e561cc4365836321fe211a082c1df09a607ec05c80d706360d3c42189b1130e16b40b182b3066a26dc4e1858b02b6447c353866b020a40822f2c1630566285a082d1df1e121f244498f490ada1f5c2f685e5105a0ecc08280ff0a7a1e4a45bc83f207922c60fd834f03ea07c40968503136626fc2ff8ef71ebd181e1a280d68b1707ec2d684d911a607444ae80d706360d3c1a3893b05ee058c3548f95129a1dd43b6876f0c7e3f243b587a71d7a1f5c3f886690a5220bc6e68fe50a7a172c29f40598c0e162a02ac05900a919660528f0e82f305e432c8335230522b60f18f39033522a63ea87771e09228672182851c2d2276064802c913306bc0a14897886244da19cc33910f630ea44ac15b1e66067c61a489382b6075424e4891886e077c780488da1260df2444c0eb08b119363268678910718fc3eb87c910551a3e34c868f0c6d21fe06f80dd008a00bc03f8067216a02a23c7c78f11c515262a492368007000c730487b800647aa439c00319ed0236001808c8f67000c3d9437b80060dea0b9c00302e521be0018cba90d7000c7fd460b8006182a433c0031f75218e00190ba8023000c008485f8006462242ec0032201216e001911090af000c813485180063742425c0031d9d21260018eca805b000c016451f8006147a21cc7710eda1d3c3ac8438908b0fcc8524837a2aa36da419c0d705660d1446e482d83ea07c48a2450b83ea07c42858964900b0d1447a42e583ea07c41728f448f87111468f81ca838b070c0e247458d4a1d123bcc1dd06b9139635484e48ea30cb492c47178d52471a384c5a724d50ee61ef83b88bcf1abc2f3426d8a3a09b2363c6b523d91a5e0f08ab2824f049c66943c98b5e0f22343c0011a8119f61a691488cdb1aa4336467b859e4532333c1ef0d8d179e16e90ea84db184c13645ab8d521a5a2a7c32f22b5063e219818e8a7f07b42a74519869a1d4228bc31d170105a60b48afe892f03248ed43558d5e19ea076c075092d035e07684cb01ad0bfe8a3825d86d21f3208cc4c111d1035e07684bd05fe26ec06b81f503e603b47a3835505fe035c0fa81f301da3d1c4dd811903f6145c12e82388a2f07ec2d38585239d0bfe06b81f503e603b47a385e702321ad428b82390b0a166c17f81fb063e421c4c7451781ae07d40f980ed1e8e07ec2f3825d81360972285cf4511490d5621b85aa85ff07ec2d385850b3620147b7425d9fee16aa06bc35501ae09744b286b501da07ec0f9847512da166c11c809b10ca10dc7d3425d81ae09740fa81f301da3d1c17f898703f6145c11d86b503ea07cc0768f4708ea263c2cd82390136142c43442ff8a2e097406b811903ea0bfc70b450b886e3e9217fc1fb047608f4269834f05fe1ac4180411983c2075447040d786aa25ec12e81fb03ea07cc0768f471332086c47a850b02b2213c0fd834f03d226ec44381b11fde02e481c877500021c3c37881b5030e035c08a811b023200c4013450b81da07cc04d82390b3627b4052888686ab142c443850b137623d41aa89ed03ea07cc0768f47133209740fd81f1014a47746dc823d1fde10d428c435583ea07c40e981f301da3d1c4cc81590b3608e404d88870a7e1dd491683550d5e0b248288a188a7f1c3c0c6450b83ea07cc0768f470a1614fc33388dd02ca12d4478466783ea07cc0768f4702b2056c25a89948a7f07d40f980ed1e8e14fc4c7815911d114fe0fa81f301da3d1c301853f08663f1a301c98702b2238229fc53f02b2216229fc1f503e603b47a388688a1707ec12e850b03e208ec6fb451783e237da285c0ed0a16166c79e88e113561ac46b3886c8a1707cc11c809b0a16145c4708fa910b1145e26981f503e204b40fd834f03aa06343678eb5021e1dbc15f8f8305d226cc08b88a48a171c243b690f91f06238212ec25d0a1626ec47a81fb110e3c847888fee8a1709740fd81f30a1621b447080b903a21ac479084370e7a3af437887f301ba1c5c81f450b83f607cc0f0850b10b202e42d38f21086e1cf475e86f10fe6037438b92068a1703b40fd831f02b23e0c3b68ebd0eb20c1c3418647048602e44408475096a21d212ec1f503e603b47a381fb133221a40cecf210e7a1f4478d40ed83f607d40f9819d059203b44e1888f0b4e1acc0ee835d0a32000421b89dd143a11cc12e89a106260c443e1863902a621144c1425d81da067444789c303f6169c35982c903ba0d7428c8437143a27742398a0b086a27d42548a17000202e41a781650c8e3ebc33e82e9130503b60ce850b01da074c0ee81d910b2215425682e905de0bcc434886510c2127c44540ed8a161aa40ce82c903ea07cc1ae80ed0c721a0c31f8641062626544348519086a10dc4c784a9133103b628586a9033a0b241ae876d042608440fd834f01da0ba417782f30a2e14fc12e860310c2222c30085e91abe1f5a301c76d0d5207ec1a7851900021f5c41f86010c121a1c503453f8ede1fc43b686a903f6180c4bf89350b4e14642f486670b7a3aba076c50b0d520674164835d0eda07ec076853f0c06169c33ec1fb01720b241ae8775069e146433e800105d6))) (q (q (ReplayFast.packedGroup 6 0x94438d422784f2186c0fa81f10b56089c2d6812d08e20bd22d5c9a508fa121423689bb100e16b421b91308b53035c284823104260844228805907fe07d46c591731d8216a42d58485134916ae0fd85a70262035c18d90ab1ffa1dc402187b900ce1b5c3c38ed91a8a34947d684710b5916a631085eb0bc6186c13c80d703ea07c417a812d0b520cf41a285570b5a16ac45288ab104611f446045ab80c216aa2d6c9b3139a208c23e8a028b57075c0fd80b9069e135c08b85ab0c0623840818c248b57075c06b831b03f607a489f900f21da20e446e821b043a03f476a45a98bd2270c464860d100228722c5c11721d914461b1888c8a1338cc0fa84ab9c2a0a146f0445183ea07c422885091116144443282c11e8a17e442a82db0b5212aa288c5111102142444586ab03f6169c06b831b059e1804815886901ae0c6c159886d111e17a415ac63f05691446284888b08a207d40f8816310d2162c22885091116058c43481f503e2215428882db10ca12ac16085f90b53035c1a2886d0b56223a2c5cf4510ca0b3c22f4511849607d442a82cd1c29142624188708957216442a81031bc1117e1258e1488a3035c18d82c910da42ac3ba876f0e1e1fc4228888b0a060bcc432885508be21a40b1833b1102216424dc15b2001117e42a81150eda1d6406b831b04963f5c21c888102b212cc42c445190da1acc0fd85a701ae0c6c22882e910ca180422f888f067a21a481584b11101117e06b849f0bd221a40b1833b11021d4442c44518c3621b413c80d703ea07c442a82f5025a21f42ff85e70b5612ac42c413d83be074447a411983f6169c06b831b143a163c91889ba820b17e48ce896c80b3041402c845f023212ec43a4119885e12ec4f1410581ae0c6c08c813d08a216a4082445183be1ac43d08fbc820b041409e89b10232077c0fd85a7183643fc284918b239e07ec28883b107660d9405c81e91e3622447fb90fd0f9200bc02285230a6e1f042c88ef90fd2190c0ae8451093514460ef86b11e423f8c39e4509827a04144d88c1b023207ec35885a70a221cf43fe8f21207e1714291850907c23fda288c1df1a2104f609e886c8a1341747748ee2820b046406b831b020a16a44364105823207ec2d381df027a473c4d881fb0172142444885a7223e1f2475e824500861d640ef86b10fa205f42c684d301ae0c6c1a787a506c619ac3ed810502b21b02284c9b103f602e42d381df22a6142439e82451e42161c2c686b109a6162c3d486f301be037402188430a21162e0fd80b90b4e077c8a985090e7a091479085870b1a1ac42698c1b21fe0d94026858b0a223fda2c5c1fb0a7f02e444845118ec2035c18d81fb069e07a40178edd209e190437187db02ba1b02284c1df0fa23f42129c1df0d623df209ec11901ae0c6c2d4411983f6169c06b831b069e07a409e82530172046428889f9109e26ec50e84d90d6648c481c81dd245a163c2c387750eda1bc43d38ebd0f8a306c87f8f21048a21fc017804300fe14fc05485090369144608c81fb04a602e409e85a701ae0c6c1a784bf11d6238428884d90d6648c481c81dd245a23a43ba876d0de21e9c75e87c5183643fc790824510fe00bc29f84a91dba06d40b288f08a7b07ec2d380d70636257449d89430b1e48c2284c15d0dc5046609e80d70a1204641a288ea8a13201406b411983f6094c05c813d0b4e035c18d860711c21acc9189039245a1dd43d38c1b07c20462129c13d01ae2164443825309570d14447425390da1a940fd85a701ae0d0443082530ee61fe4903858f098621d2129c0d7063607d40f88357202e0b2416588551e8a219209ec1fb0b4e14241298879110e21a425e888f0d4a04f212ac5ff05b6452a09ec15903f6031426c80d7063607d40f8813d10da0d6c3ba876d20d23af481e810f048a17e415782c710c9094e0fd80b90b4e035c18d81f104a619741a182551eee1acc9189039245a155429180a501421dd43b686f11d7a1f14790824500be010c3d78539042e1fa43f787eb1db21b7c156c6c303fe0a7c2ad904b00cd095606b82310466094c0be8029003e009400b89bb098212ac45a42538a1205f406b834704a6261c4e189b10c061364352864103a207ec05c85a7069e095445282ef0c7a142c3af870b0d120ab4817425589b207ec05c85a7069e09544b2867d022a26fc38582f10c79095626c81fb01720d3c0fa81f1025a0b8c4d9863d022e1c2a129c0d702fa0d1c18d81fb0a2202e42d381e903e23ddc3599231207248b42aa8523013a02843ba876d0de23af43ac87c51e42091402f80430ade14e410b82f105c60bbc29e858b108e26444b8902f04a6095476a458b83f602e42d386b301ae0c6c916876d1d7a09143ba86f10f8a010c79087a72072028404e923103a207a426c8c1b21fe0d942c5815902aa29cc826458b83f602e406b831b245a1db475e82450eea0d3c0da853f113e22dc44d453f822a045c3c7453d83a207ec05c81e9134227f44298ef91442260c464815909b2191433e450982fa035c0b1853d0566142450e84bb13e914f606b853d0a7e0cd4430453f8a7a19740be80d7066a162c4a2453d8d4a058c17b817d03f6169c06b831b069e04f428485ad10f2220443684d9018a056c31f8fc906b61e8c2c687750eda1dac3d38ebd0fae3ccc6e68fe50a7a) (ReplayFast.packedGroup 6 0x5c00f833506820f541ff831b03f6012c46e89871f123ecc3ba876d13321dac75e84a91e422654366882e80971a940fd85a701ae01640768119002e007c19a834107aa02e41ff831b069e07d40f88641020a03c40ee8f870eea1db43bb8ebd1012012c47884d502ca06d43eb82af021e17e416388d8809707ec05c81dd0b4e035c18d8f870eda3af4404804b02b2190435281f505320bbc17882e3117a284c4bb86870cf9012e0ac80d706363e1c3b787f10eda1d643ba876b0c821a940fd85a7069e1354212882f0fae209c02583650d8103c635281fb0172035c18d834f03ea07a40f8884311c2180c4db81d109aa04f4387876b036a2db40b0882f1e66039404e80a102c61e6c3a4800f0096046c0788df282c741c468586d4827b190435281fb0b4e0d3c39e87610fb6202481785f905562594171919e820b12bc00b4029886e094a00fc3d503f602e41ff80d7063624ec2d386a503ba3e1c3ba876d0eee1dac75e8f211012007c19d89370c82009425b894c804b07ec1a781f503e213540b287d7036a0abc2fc810f058e24d200fc65d01ae0d1c46982f702c61b34417894c802f046407681fb0172035c18d8029003e009400b813d12860d0419a85a70d4a23a445a898f03a23e240ac87750eda1ddc75e88090d0e19040fd834f03ea07c481e81b5055e041209ec4350cba06cc11341198cba03b402c8423027a10ec21f81ad049604640fd86a703be13b43e787f903e5092e06b8029003e009400b894313da0d044748fb3116904f6211813d035a197407681b3138e089e0fd85a701ae0c6c806858f246223820d9c0d7068214f20d6c42301ae0c6c0fd88750b4e1a942c78f1f0b8622043fa81630fe23594434413d8846016406b831b087a04f44438fc710d904f60d681dd049a04f20d6c6a5035a1f4427689d2835b035c18d87751f0e26ec06b831b0eea3e1c0fd80b90b4e1cf41228f210ec21a94076893b09a607ec05c834f01ae0d0419a88e10cd6261c30188b1205e0c044b240ed81da1ac435986a5137612f44e140ed835a035c0fd85a704a203b4228831b0052007c0128017044e25940d988b5086a092c1a289c31e3e0aa2125c2f703f602e406b831b0c0623840e880a50e1906ce12582f701ae0acc1a2860311c212d40e889b70c8e06ca159c24b05ee09e406b83471386190412681b302ca12dc4db41b383f602e406b831b069e0c143ae87610ebe1d8c3a7873b10120abc0d9868505610abe41e87de849b077c26189ba844f06b417b80d703f6169c12880ed08a202e413c831b069e0774855900f1ffa1dd43b6876f0ee61d643f887f9044e09341a382af1082260c32081f312da12dc4bb84d502ca06d481e804b0d8217b42e942af81ae06b417b827908a203b4128831b21561db43ac8227049a0d1c3b987f90992035c18d8fd705ee09e41a384b303f6285c0f989e8849b035c18d834511b23f5c25888f0844f03b406b831b21561db43ac845105ee094413c817d08be0d1c11384c712d9089e06b831b1fae131c25889e8835b035c22881ad067a20cc4c3845f098e263a0d6c1fb044e094407684510172035c18d834f035a270c4c189a103ba42ac25685e50eea23f426a815b036a045408f88c908f6282a0d6c1fb01da114413c80d706361a940d68987068e42ac0be87730ff207cc4c782b3086e130c4cc41f38d4a163c30b41ad844e0944076845100b20ffc0fa81f302c612b4157824d02a60c6431c81ad136e056c47041ad835a1a940fd85a701ae0c6c1a790ab0eda1f5c30482bf11e2117c7d989e90976283a15fc15b11da11dc47242b383f6403c2d380b901ae0c6c7d392311f0a00bc76e42af81ae0c6c0fd896512ee2364855900f08be1dd4366876b105d09360fd84ad02c6089c07684510172035c18d824d136e238426a81d10e2a121c452424d83f6169c06b831b21560934342883e849b035c18d90ab0ee21d3c0fd85a71ffa07e43b68775201e1a9405c81e9055e06cc26a8001056223c44268fa724623ddc7c2858d04990abe0ee86a503f6169c05c834f036a1f5c08a811f0c7e27fc23d88bc844f0944076822708a2035c18d81fb069e25fc2d382bf055e26740b18a1309aa26fc15986b3215628843b6883f102d0abe15f8251044e25fc0768451049607ec2d380d7063626fc35990ab1ffa1db421c875903660abc7eb903d142628841a288f908be12d44f9445f8d66035c18d81fb086a02947d342bf83f6089c2d3825112fe03b406b831b035a054c15f89bf0d6642ac3b8876d0e9e117c503847913ad140e371904e88bf07ec1a781f503e618243eb91a70c720c644ce42bf92fe09e417a82bf133a058c2568a1302b623e215fc1f508bd0946076822703f6114405c805907fe035c18d834f03ea07c4096850304a2281c4df84d703ba42ac3ba82bf036a05640b288f90966284a15fc1f103ea04b42818a07021e045c15f82e91189094614f80d7063607ec2818721137e058c25682b32156403c50988f914421dd40ad900d0c7e1dac7bf40ed844e07d40f882c901da41447a288c505ae26fa076c0ed059a0b5c4b240ed844e094428480ed134a0b2c4b44509914a0b2c44d425192fe0b2c4df4227844e0b2416c82cf05b6142a113c4510a1216a4113424d808600bc03e856f04a23494126824f1da909463928edb0d96)) (q (ReplayFast.packedGroup 6 0xb4453144df89be32a22a1cc470a8632922e1ca47154228c47d58a9e8b5b076c51745ab87e2111a2d4c67503d110f621e82d51881162e27981e68afb3da461f45738c2a184c28f45698a7236ea2a5c57d03d104be011812e8a9330fc1678c8a8a870b54589453d83c6066a285cbaf05a22b72085cf510215142630586368a0337546e044e189ba1a4c8cd44df98960b5458b44dd8d6e19e20cac6930d1618da0c8c1950322072a23bc4771bd1052e0a3814b0395136e1458e4289a32eec56b82dd179912d643581ca810f0d441328087005912b653c8a9f05a62a2223dc0950395002e01a86fd0dce002a23cc0f5025d11de1458e6a88bf326c1688c5a88bb096c16285450acd116e64482d318a111662178c8288af41f43d586e288a3087c139444383d637f2220c17502e200b221fc09507a110f616882dd18b110e60dd8fc0880f22a48a343c79142378a083c3c70caa041c21044058a4a0dca1e9c42b147107ee01983e503f50f362968f6287770a1489343b38f8e3c8c88c40938126072a02ac2e310bd01260248054871b01242a443718092490a1b7c0490ae50d6602490148603012490b42bf809218ba0a4c04902910ace0248f5884a3012488440878092021a117c0491dbd089e0249116843f01242ee420f8092152a0f4c0490d3d072e02481ca8367074c18f8358835b149440185f281db00d46f040c381ce05fc08540499a26030c69a803906de012469a83d707c613742708d55108a34f2061cd5b03d203b469c8d350a5a1dec1b080c30366087c6aa81ad041e347c0f580f0843f1e1c02480c309ba13844228d3d21c2083c68f41e98efa1b0c69a80c31a9a43747968623042234a2076cfd90185012669a822f01860e946a685271fb20e846b48ce500be03b42688d1700720afc1b98d791aee1dec3c287810b9a03ac3c387ad0dfe1f8422b8543021641d4908845d02b6073c0a187010f821b3c4178049080e1f4a078c5410e31030e6898ced018603b409d8d5b1a6a3d046a440c39a6a33b407680c30c36087a061cced044e34040788d4d03d234e40228d1306c200bc67080ed09b6137c2708d5b1a9214b40d9911901d63d74907877b0f0a1e043d5813102721eb437f87e11a4612448af84591dde4844853839f02b618fc3518d3d1a8601fc06180d510ee1af2078cd1306c200bc67080ed01e2149c180813906e20f541b98d5b1a921dec3c28781036603ac77487ad0dfe1f84907915f08b217d408587ab0c42056c31f8d23214e34f403f86bd0a0207ac1dd80c321b5089e67682511a8609441598d4d07f2089c689837181da136c26e8d350a4e203c6ad8d490f0a1e040d980eb0dfe1f842fa90e302150c060768d350a4e3d746a442b38566350a15fc0ed1eba35da159c4db09c20fe41cf844284a309447898d3c84a30afc6a68ced1a6a00cc12883d70a4e0dd43bd8ee9085e0aca15fc2131a510ace838822b1a45094629383d701e244ca125c15b1e91087e0198d5b036620c2106c52d0495053e07587aa81db0acc18d82511a92087c6ad8d13029e186c31a8d4d01da120c106822fa1a6350a106c0eb19c206cc69a91230ef61e043d687e11112115c2f7845b0d4a18fc26885b90b7a3c720a7cd491a2603ac6ad81b3043e0d9c12884dd09c2053c11783a521ae08346a68d351a86347c86e80ed0072448c0f5804d0ef61af438c878700f215a487083d31a7908be6768d131a92356c0d9821f04a209e41038d1f057e08bc09882f504260a7c69a8d4d05430a8447142bf83d600c402280eb06ce137427086d70dc21e1c3d686bd0f0a43244448079076634f420283cd1aaa0f541b88d34845f087c6898ced006242020a7cd491a2603ac6ad821f06ce0acc12884db09be12440a782271a6a33b4296804506e61dec1148d2304621eac680421f9a920d9c1598d5b036634e486d8d1303d23f640758d4d19da03b40788031043e1dec4078d34843f43740f58ed90e321af488581ad043e08bc6aa420d841a0942159cd5b1a5e0a3468942af806e0dca154c663103909461288d2884a728ac1658a2e84a3356c1458d12849b1bfc3cd424b850a3d4a113c227007200cc67442279a2a00c4678421d859a311a10dc5270881001601c800483f703543c641e989be13841cd838c836717346a441ad8ada15bc69e90a71a45062e2fa84ff1df5016602c8b8882c70104013413d83b2162a08dc2d118ad04666718c95161a0b6c6014105822e0de2078c043008a436a076c5251ab501668df8b7880973e4455f83211581009616c85e90b1e19b200fc27704e60a4c850401781da035c00b801f111e0d0c430401f802e035c0128341066a0d0c00f89a111fa05640ee81fb0172035c18d834f03ea07c42d386b31f12117c3ba876d13ea3af43ac88091e42012c50b84d51e06191c0da83010fae043c31489828097035c18d84a91f522872012c0ed002e07ec05c80d7063625741a2833d1276234c49b81dd0b4e1acc7c4845f0eea1db43bb89431d7a202401284b5129900963238024803f035c1a189c2802f03b406b831b03f607d400b883510c21a944368341066a216441d886903a61dc43ba876d0ede19040ac874f0e1e1d643f88d7f060a086c10e92390b1e16347948c6f031600d414c907d05e20bbc17186e3111621544328f812049005e06b805901da) (ReplayFast.packedGroup 6 0x1ab431248e9859623a20f2c1e520f12146428867891d7313464082d3196123a61a088ac91cf15cc7cd42cb815a02ac4248f3681270b2c473408f811e024a473c09f17da0b4c60048e585aa30da129c2530ba1238674c8dc507ca3a423a4d0410e922c2c1668c3e91b310440e5411b8236324a2bfcc971036335a187cc471526327c06a8efe82570c3c2bf40c98256032244fce9d1d460f74755476391b246cc3b1809e8713227c54940c981920e2246fca4d23fe2912371c8ab0dc523766278c8891b72af45b18ac105aa2dfa46cd1d91915235e5618b79170a101c5c343d181220f4236fc1c70dbd234e04881ca919f234c46b88cf1625235e16d82d71949234e04f8c0b05ba2baa467c2d91675233614687f49197074451c431390362caa02ed1970626099418b802d037e070402e408996062c9c57a8089158923265a68bb5063e2f0a3fac663218d19b63fa8e8f1d6e3a32025c04b0cda2c5c18f8b0891032dd444045f7946610bc592457f8afe196a2f8c573058905ee0bd804889f717dc27d85f0918f1a6c13a48c59846224453448c3886a10c4538400b80161d9c1984507856609dc28391f291170db43bd8df7111638da460cdb5030a37b245fd201192d22f65fd8321186522e618e832b18f522064408c69064e32a2455c8ab191a0cbc5bc48b7996632041968b82916b31ec64b831f171d22c665790d9190122ae195832917111cb63968392864b319c1928ca691530c7419590d918f9229681d91f51839228619a9170913f2adc1908a869137324c63b832119ad10b62168b12912731fc21b8a80911f223c55b842f19b5223e2158437155d22368e4802c91171e1c8644247848e300c5ad832d184d0c2e15b830b03950f1e2de8e4c85070a0c1e34247848e325c1978b7a848f0ca4123416d82da066a437d12d10dd221e2de8e3a91032dd45bf483984c60a6a396c72d071910b6517842d161d065e0df88388327065c0c981ca90ff10c463f487d886e0f4a0a5c699029521e613a918f04a11c8601c8f608d3703d439046918d361a4431b48779c0a384a43ac30b03260d1a200cc1910363002138c0f701ea100413848718a960f42437ce4919de36c22a5c57b0a95213e551884e8283050486c8c01191a2c2c2a78b7890db30a4535842b14e121a616e918c87a70f4c51a4867946610dc595486586a6183c1b7486194d210dc611485f8a0a421242cc5970a11215e3418fca90ab1adc28445ed86a617b2429c6ab20a5200630788008d8700dc361484f954e10bc66745df8d321a542ef885c80170614005484d96d22b244038b4c908f0cb4631484390ba107a420c695083d20fe2b9878e907b1454793483b9c52369c1ef8e24907306e40cd442583a61092403c1d9100d20ae06b886e880b00e420243b380720eca061c0350185069635781a48ca700dc5d142678ca6099a2d7c1d51055041e2d78106906b10bc60d4833802e00b20bbc1f702ed20b60e89060877b10bc1de478d80661e32212c4d50849205e1a6906a900f169c7f6415d83da057237ac34d0de920163558f0690070d346b64801a302215a3fac7f507c63a4a3face9507ae3a5a399c5cf0e6511de23b8e2a8f3730446598cb117062c64656860d839e18323cac7950f360cac1968b5c85870b0c8c0884a8fdf0fac62f84ec8fd71af484647c79616040c5bc47a3a1e638923cdcc0b065e2df23cacb93194e0ca461946098c12329a3c9cdd91626329c5be8ca30c1a32923c7d18110cd1d8e16b8b208a93333459182dd19190b2e2a482cb23611d7e16e82d315f9150e61e8542843b08743af8aeb05962be23afc2d105ae2fba3a4d04105960b5c579411b82362caa398cc51163e0b44644417382e6072a390c0f703951b9e3738c7e84cf099c1894715992a17a464b471199aa31e48958c948dcf4704373470d8e1a1c44605832318cd1c46881832917f51c365be910316e505066658b1f19122e140a08c1883672e146648c8918e21abc0d9470b99962e14644921b170a3f3463847018116195a0fec1fd17e9145e28b8c6a8dfb0c7c63a41db83b62c32373cc6516f60c9c64b46e396b230041968c1c8c53129426746118d4e47a427644a383b20716195861082db05bc0b641c3822e255a0b6c1c3038a05b4314420f9d7a3daa0a0c6a9028105de222820e82e3143c0bb84a3005a05c439646df837e02644254451862e05c4228831282ef05dc0ba865a8d3f0d4c425802d039603dc163417382e610fa062c0c520a90f6e1ed869f1b551b5614d901904ed1b163538f148d8700e46d0469f87b636ba2b8ccf31e2d10061a881ca810b15c404284010f2a4382342c045008639da33acc2321b2300a338ccaf1f8e3202336c04b159919ae37f90e68cab19545908af305a62c2a32bc21f0535195684c82d105ba314a321cb13194a118c64f443da0de10f48e98b0c887b10f483645c38b862a7231ec52d22d239ca31ac2d3175518be329865710e50c66329831882971a4c31740138296004a317c5830ae518a61b7865a825f006c097460d82061c42304cc0b0bd23292303cc8d180217a4645460380920e4a2f7c483090a0bd22d4c6710b5117b62b981e88bcb0b9c31b44ab895638ca10ecc0b043a2c4a2f1c5750ca6147a2e1c5c314cd177630082cf0d89174e54484ad22562a722e8ca651452))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe424c8f8f07d619942e681a71062445453e81f3175904fe17b86b1103604fc3f783730f0a1bfc3b483311dde38f2189c571103648241898c5719aa041e1b4877081ef035c04c8421005a167c13280f5243e43441c49221194a1aac42540f5a44215c200fc2491d82111c41e84230b0a0b2426781e72142007c08380e301ea03dc2ce85210afe104446c87c31a62022c1b083731a6e34843bd804d0f5515fe29d86290d2a1084059921f126e31fc40d8a96829f111c1ff80470d76081c2118211045a08cc11a85850592121423683970bde3b041a985b3096633742f683a90aee103c85e84a119f214840cd8023039a15fc36a82b904a207a431c814f0fca09dc49c8b9b127a299460586ef22cd1f963f2849d065602c66528c9f17861aac2ff834f01611f96358813f0fde0a341b98efd11fd053e7608e35029e36a236ac28316ee09dc5cd8a6517ea30247f88c0a8bdb00f406b82c90bda0adc24b882b10d607340dd80990afe1084016921f0b3e09a486888bc8bdb0b241418b770cea487c45e881b123e43422d9cec10b0a0b2426790a1020e1f942ce8e351b5214840a7c36106e6378c71e8e091b1e48640a7877a8a7737642b8853b1036169c5ea453b9bb224d42b8449d9226169c5f2413f8d62206c276853b0f9a1f2c24e87030f3a0fac0d3813f06c228bc56a88a30ddd15fe2bf86750ae2206c0e28cd482d305a436a457d818e2272023c04708fe15f4119804705920bc42cd844b080115f624180468567300c5bd832318c9022620a884480bb0c745b74047897a166c16480470722011c2d982ef05c6081c044859b042208b411982350592132c3378673007a06cc06b835104ce23f402e41b391ae38ec6d881850365011e2d982ef05c6084c1038089042208cc06b822d046a0b241d380470962132c337867303ce0a6c48585ed0ce6166c445857d108a105420b82b31a620f94045488b91e621ee86c8657886e2a2a023c213011208441d3846d0b660bbc171823301ae08b416484b1099619bc33980470bdb0d4413388fc808f376433982331c76166c06b85850cae011c2be887b070221122d9c213040e02242c9859b0b2e08441168233046a0b242d98401872223dc20045b38ce619bc26580d70b0a0b2424283a70bde0d4c2b985ed0b66217420a918710c21cdc1ed883890c31f9471d436d99e60db43bd87851db21ba47f08db31b0234946d1483990c217ac401c8610e1a10dc5218a8a8bd7390c6d485eb1c6a382448a8d8e8fcb37640bb471184d63d1a380c1df0fc9195e2b8881b11e50ace34d82b28113166c2cb822d0466022432b90a11e8e40b40e0817519f212f406b844b088e12141cb82f5084209ac42e46578112084c21185930b36165c11980d7046a161416484bd0962132c3378673040e112c22384850bde0e5c1ff8dd90bda05dc9028e3519e6487c44545db99020ca45c14571977a26e4649453b993a041458842af813e09dc6058ae30e0a301a13bd0d9120e2e8211fd1bd0ef505de386881b239e169c5cd8bb106462d0a044c089042208cc06b822d046a0d44133864f10f600f433981771209022625e859b089609dc119829b0bb620e411a8673099612c42e482790426108c2cd865d0b0a0b24242846d088e011c6958301081e487c72185711c69011e14d82490112011c38890d111e5011e2cf86570e02111469880470a7608fc85182ae8e231c4442690d116f91c4638880b9100648bc5e14803a1b20c7c5da4711a45e243a13bc4ef04ed19fe7d18bc884ef166c225823301ae0a6c1248235099612c413c84230b36165c32e8585059212141cb846d05c6111c13b885d004633e421080b3011236a47218e3d1c7219fc71a40899bb2200c49b871111e6022441182ff188124de6ec89371036139c3e687cf0e9e3b444b380a516fe2d8c6e78ac0926f376449b80dd014a21345be49378dda3b443a787732412311c6528dcf1625200e487881b14ee2a545478a9110062912487ca93121e292a49ad1072441236625088d892672a0c21b8c7092432484498ca67086e3062461c8c30ce924be7538dc8925b2464659492994ce10d460845b38cde0c041c685b28a8b1514180490b9b1e242c6fb8e3f1ac238d22bec23507b50e46458920d21b20e420d9c1b321b22c2c906857c87bf0f7c6db492581aa33aa491c36106ce3ae2490cae5173a30044038bec923b302c5f78ba1100e2baa425cca318ce2c4c6238ca5178613540b2864712390b1e42582c6923f169c5cd491d8172169c33e491b954210bc65c4919886a2a8248ac07d03f5244e91091cf194d213686c884c921f436418f8a86921736a406a8e3a8dfb1bf464648bd917a0c96192832b063a31f245ec8bd1815242662e8b39100e2f7a483c5a7244124161c6805c88ab0d3c22a40db814a036a481cdeb051a39c2157ccf3055d24061fb844a91ff380c8648e5a91c73bb447148fd871a21ea005c18500150f7e1ef8e6291f7292c2178b90887f15dc21f427184e209ca0b9c577082205ca47cc8c310c123de71d8e6b051a37a247ac8b70ce123ce649922717151b9e26790a10dcd23c604f8ae905ba3012477cb9b178a0b6c56a42cb859622b222dc45b199106b62e681ac87b30f8c1ec8e9a8e5b077c522417b99920b64644401b8e5a006c00e817a91db2d941698b868c4b) (q (ReplayFast.packedGroup 6 0xe8410b803d057605cc0a041b9845a10b20a7d1f320b2031c20e40478e1a011c0a7417783be45ea02bc47d0886161404f88f90d5606e42428dd900ae13b440d87cf104a2e6a02bc11907d64792000c44308fa002c116823508ae121457080570e6e388c02390a10002376413d8249058e133c1c28f31154e315c5958bd502a603d605c881680af11f40058457088608b411a844d04f612145708e231bb2079c2c2847707420e7c0bb821706a2428402b84cf0b26193c33988d908a2167c41d80f488af110c23e858511f206e42428dd915c2206c4dc8b9a889b111c0b484768887002c14e442da142133a20fc125083715cc4314141a43e0fac1448140882f082c6e544158abe080c10b4401822e44fa1f5c09f0d560f6c82983df91de0b7456743db96ae0b7455d42c788460b1c47043d3874e081410b439596ae40345cd43918e9e373a010c0210bed07260e4869d08390e360588e3a87130e042d88418870b10c443d4383886a109c556436f87e6106a1b6c4ef12010cc627a86ba862714dc3ff430d85720c340f4430f8afa107a163c28d1b420f946f242af8afa023420d427596ce2dec5628807168d099e59f8b571576201c5a9401180221a7a09fc26b027d03de07b8a9284a315cc135916b1e6907f67ed920283e71a0c8e741cd96ba10dc52041bd9d8a10d42188a9c8373027c5d08b5d1846214c53841b3925e3a820c0c0330072360a0b8c279114902ae05580ad005905b65fb8c01063e2d620b4c84f154605b20a7c177103606c4396413f8f6a0b1a063cd6f088d011e38684311005006e0e081bb0335002e00584bf001612ec023813f001611f445b885f04661b8c116805904ce42841a8801b08d611fc11a88a10c3213c4279836f07b60d442508cf9214a47c430180c71081016602c86fd108e0bdc193805882830f7c728413f842608cc11a82110036081c485401b89de002e005814f09060bcc17582f1008e08cc2c282c91242006c37184c9072223da00dc00b05e60bc41088213029e120c103861b008e08cc1168235059238ec6958da91fce0ffc237863307220f5409f84f9095e13241f981e70282006c34280d5226638d20a7c00b0906240209fce3f1c6a411c6c740b181622d544e2851681ef10ac21b8a8c816327140fe8b54803f11b41ca400b808e084411982350592002c00f80b1042604fc264820705de37642c2890b23a21ac407b814f21b213a45dd89a713461bbc544414fa3a2224c8ea40f79bb203da09fc2330162002c10984c9003e011c1088235040e1b8c485401b8dc6006c17b8e390d9a3822058c13f029e02c4023883d003e002c1168233046a16141648171072205a40e680f783022eec07b8c888303206c4838bca82e3376426790a1036624cc496844d2419053e17180b0827f0bbc058c01f001608cc164840080973b1447a401f87ee112c005c2330016084400f829b049208d401e80b1099216542368485008e035c116858505921aec6ec820704260b8c1d3890b03ce0ddc09f804b029e0d44133800307020e141c6888f19b211e40b886ab039602cc0dc88fb065a06046238519193d06e627490d90f9a10b43dc836908c631120a7cc7f086e436454b404b9bb2035c025826700060e044478cd90d56053c47d832d1526069e2178c98829f13a486c87cd085a0da43828c448097224c440804b18fe1c1486c8ca0827f36c46f48185109a2d0c5be80f78b4e4342065c3d3085e2cc2058c00b05c6081c00f8211008e084c1d38377107a11b4242822d046608d41648ec101621cdc35580cb086204fc07b814f02d207340d3877106ba2c4c5e18a93061e1d120d3c43514720da453e416d886a109c555414f899e428443f40cb8d5600f41d3884f12160e0c373882b039a21ec6498b2b18ae041c1ae40b18536092442f883d0c321aec13c85851c7602c4065817d096605a466e81cd037a0dbc2ce8521029e0bdc809863907b60ea40b6849d034e311c3218ca517860d3430087bd0d5606de2d387da82db1ac440d87ef06620dcc3c18766829f1aec283802319f20f6a065c4cf214222040258c7f245e0bfc40d85a7175102c629d8169039a0c4a03cc415074d002e108801f090a11b40238233046a16141648207042601e41ea84c90016242c044c8df086e1e52005cdd91c7623dc4308db104ee0abc17b800a80f3007c108848504260e9c10380470d760bd41a9822d046608d42c282c9107a02c40be84b301961cdc4618283057201e41ed808902da0734218813f038a10d4549413f886a2ada07bcda907ca38d203cc2831d8200f414f80d7109e17ac1c180f704d200b403c836d1b56392c6c88e0b1bca37e41b380eb01aa010c22b40f7913622a432b40cb859208d4119822d0422011c00f848505ea0d4c10382130b0a0e9c41e80b109661aec22188f71246027c33a86ab07b615dc04484a119f2066c01181cd04ee1b546058b9b14ca094437784ec8163133c0f390a110c21cdc4618839050609d44638023003a032c20b83da803f0fdc02386bb040e108c108822d046608d42c282c910be20f4223814f04f20b8c177846d072e186401e8ec10536092400f817d096605a466e81cd036e06e40dd81bd092e0dbc2ce852101ee0ea420781e90c72196c189813f093a02c40d3d20912121dc43ba876f0ee61d3c3b5879f0fe2) (ReplayFast.packedGroup 6 0x1b84156459d8e3e349212bc64504ae2ff223dc20311cd0e660f18017067647e479f80ad10910c8e7448ea90c463ab2184ce2f0b7a38aa162ce310b7a38ba0f8c1f10d360acc44688c6856707c434d82bb08f600b213ac8550b390976159827504ba0b1418f8b0d05de0acc18d829c858b31b412e84851605097612e8275063e0c2212ec2c505660b8c12e4309858a0b246328a850cae208c47942c5858a0c8c1438c80858b0c6c16288b504ea0acc14b82490646319454581590b7e2ef41cc863d061116fe63282c5116a191c317439981363fdc1cc432384ea0c7c1914399897a324a191c2c5116a0c8c63c8c6505ba2a1428d87750fa23c6c25e8c7686470b1445a831b09c2182c13a831f07322eca13aca49058a22d45bd831b056609d419184bd171509d617885bf09c20bc414b80d70b0a165c2c988550aaa21cc1318f6d04ea12345c545bf886e2e0c2448b8a89c31794270439983b20b1445a82b30636035c2c285970b2621542d385550b7e0b441cc91cb10e50c8e63c8b8306461214562432385ba208c52442b385660c8c5b8831d16b50c8e18f832917f1097616288b5097a0e643058c7916f6073c632832318060c6c479825d21c9182e16288b50636035c32b88f30c9213742c285970b26182c32d85551a362a2a32dc00b2335195e16284bd1169192616288b50c92192c5bd8c650646300c18d80d705e221cc0ca4643813618f610c82388c5f12c464842c5858a470c5bd42c5865a2cda0a5c6df02960b12314c3e9235918661ea907a8c07183c8cd40a980fa3b5c37287ed209a02a419387ae8027025400945f78c820c9c8d243338e5e1d941994141828223bc16c82d715b917b651c8b13201e2b6a2f2c0d70d6e15742b08850892b03744b3843e8403080464944098d2e0d721d8cca5156a403c5f140d9895a036422d42778b4a179205fc0eb006214dc3c387ad04ee1c646a28889076202fc204418d8352033c0c6405980b21c2c895921c88b3116454443ab875620d20fac3a907f906be31781f482cf1f3c0d78f788217173c074810a828707642ff82dd0e2503be16e86ab0bfe169c05c81d7069e045c26b91b5201e1dc43ba876d0e061ee40da87d702861184041849501de0c0c030806302cd17ae352858f2479179605d81d7084e0b748da85e3a4421dd437887a7227203722edc56f044516ce01b90ce8b5b3e747ca4599a3261c220edc1db1926076459541db83c2076a2bccd750af2341223cd04308f1165614291288aff2a642178caa81f3070407c4577869a0d2461f421f970e322c6629273199904ae10f812b03d1047e49f8b1b023e2bca2b9c53903fd15c660e858f182113ce32786b90cf105b60b6805d89e60ca402e455fa42a39222a9c279068d14ee32784dc8a43176c60845178ade136a285cccd191a0b4c62a4507a37239ca252c63d1e310dee252869506f513e65c28fc716f113d65c28431170513ce8e68b7889b714a42c88ef51de112760199096892f14b4364447980b6085a22fc81b1919115e2da916288a31c0c3dc8f9722f2118a1f5c69707d510fe34b843f03ae2a4a07cc1c701f215f2226c1cf1195110e45c88be887f1a5c1f58b12885b2a2c86c8aa6834f1d0c37c40f781ee10dc0d343eb83be16b21efc4c7000109ae33b826a87b70d841b18eb28787441c56043b595ee2c3a143c233050d0dee0f4855306f50e161ed809e850f120c14343818b2619cc42c416b82d6117a173c2e710010dbe34086c086731a8c8f042c789aa220a0fac60f0bc9021e0fa808685830ed419c428981ae1eca143c485000509de2d085a30e3109b62af851e82eb178c809416b85ba310a09fc50b178902c68db84ec8007002c14e80028113150c21b8a7e803f0e84905400388fa002c063826b0002166c00b822d046a1aec00f8073074a0e74104800315c2388c715808910da006c1b740038b3216541a9883f0ae602c416282c100460f0c00186df10f2154c34a8bfe803f08d401e80010b361aec00580c7013e09ac2cc85950b0a005c00f855f0736082c00184c91bb202c4570814f1c46369c0e688df01aa06146c240b186a620fc2b9813f00460f0c43c82c0803f08d4116859b07a60e9c10b8415003e000c13685c702d605d40588e431c7e188c711426b87ee0002100c43723cd06e60fb821682e710fc4698cf880d70ba483c40018016000202bc20904164592000c29d00160004035805682830f7c04f4057800212fc02b4071984e300c1908bf880af031c04f80570b0a01c429788f902823ee471583a1042e07dc0a7869717361cd4532414f84ee2e6c4dc8c0a818f031c0a784db1bc5053e14482871bdd031e7118e33051a3782038c00100ae08d400d8071018d050647c809f119e47940ef8d1b24ae188c34185a70c222e92063c8f923e641642c2814f018e38ac46791e50e0223c2038c14f089901ae00b823503c60b2c79f901b00e201ac0164129919e4794219811880af132c00040479c5639ac1448e3a8003015c23e800b0002110c22680470252050471181b9016104a603682010252125a023c47d0016015c226827b002e000422185850b26165c2b9910f02e609ac0a080471c4505ce2b9851f10ba157c10183810aa5050623e800b00ae113413d848503ce005c00083530886161408c88cf23ca10cc11a8477073e))) (q (q (ReplayFast.packedGroup 6 0x356426983b907960fe46b58397081a32bc2a883dd1af90fe66ac83b9079634641e6877b0f0e136467a43b9806600e467343a3874633fa1dbc687074615346ac83d507f20fc46868d031a0e0edc774877b1de233ea1d1c6871ab20e8c2a585291a6600dc1f49249077235c41f884d5094e112a26ac4d51959152e2a68d52874734cc6ac8037079615346be854b0ef61e1c1d183971ad50e8e82f84d91af60e8c67a4551879635c227ec52d223220c43be84fd0f111536143836d0d0d152e2958cfc89b3136426b9246876f0f741db40138122004a2a3c4a71921093e127863b0ea514d66c08d9107d2366a290ce2507d238c228ece470abd144e0ee91c48587005c03780690585143e5bd84bf192501de6a2804521dd013e104904500ed003e007804e8567003c15941f1801e07c20c8c00f0321004e0078012811f003c047430b801e0c2a1bdc00f06f504ae007812a861b003c1864173801e05ca20ec00f0839142600788708327003c0c94501801e152a27fc00f0b510126007804886e3003c1b842bf801e0afa0a4c00f0291089e007822683d3003c0f441cb801e072a279c287047113c60ea911f1d762db225ac04504b112660ee85a50176178c28d444d83a2074c54542c3801e078c25a4015802a09a41614445a3562e6a21fc28d07d2198c21f415180d205421e1c85b0d1d0eee19e84f2836f0d3c0db43b58a7216721a9c06900de11021a8c6231bdd0c1e36988ba85530d9403f879682d705ac1da8b3284df09bc76983c28117040c329402d80d201bc016400f860e352c0458211001e33aa045cd27055208cc698808b006e111429c83511aae188c3ff435187d23542007c08b1a620c1c84482a91a961114021803306c207ac11482331aa234841f4862900fa446c12c85b30f0a003c07d8d0e85530aa41a8800b1a4d0d46154835105920d4c143829d01250d4624382c905520c1c1a98691050e1952154c08b06a21bdc83b8d511a62026c2bc80371a7634ac6ab856d05510c1e1dd844d088a085467580430426349c0458d3106a634fc1839213095a0a1c6a843bb873e13bc1dd808b1a5634c4225890108920fc46a883ff1a7614ac5f486631aad11361098d2706a61594243874904260a741ddc08b042a084c69884451a1e33ac6938043027608cc6a8852b07d20962183c9251a7d07be2968746839f0d8402287ea807f14a42e78031089a0f3490786610cbe00fc3bd40818072113201fc3b3041a073c3a0859502b20eec2e780e903de00e41b084f1060e15bc38c803f093214d433e403f807e020435e44f18c020d343ae875b101a1f742da90e889b7056481b8c2d23f620843d5803f036903d688d87850dc21dec76c85390086437c692821b0f6e03d4032400f813a018400744999e16204c874418b8cc614a40c5443f887e125e27f84da889b125c88c41fb8a4e07ea21fc5290bea3d5440a40f186c603c20fdc5f51eaa203a0bfc07d0a5607ec1b0856f030605fc017881d0ff61e34352877b019a3b9411085a70b8a1ff40da80e500821eaa027c3a1009d107e1b385be85cb0b9420f42678b36099a1f5c43f09c60faa221c1d508990f6e1b283da855f3c6c3e48ebd1e423fdc3e787f90d62185c7f8904d1dae16242d384310b8a148c40481eb0a721cac76d80b9112234941a784d30fa21f6c30287a11fd22bb43e0849906ce1c720bbc1e102ed094628e8250807700ec157441d87e22362163c6a7058d01c622180708833238c86443e787c22aa21c5c3a9105d0e26178834309c10e1e0d48d6686030d3435186010d11059e0b38f6684db158c13642c58d561a94666426f839e07440e98a2e84cf0a1c13382c504dd04f6081813c858b12f40de426f9902132c5c185850cfd099e26585210016370a073c0e704de030a0e4cb1f086e28c20ddc6ab19921ad4645419b83be3f0c24a4185886e32220a7c4632332003206cc0d90392066c2c285b1083a071c05984190a8e15441c485130a1e1434282800b0be2142435084f1037611dc24390651bb23184119814f123a099c71d8de90ba206144da41bb837609ce119829c83770c04498419b8b6210641c583890392036413985b1083a06ec0e082330335072606c85b108320e2c1c481c904e7121c86641c981b2121c1c485050b62106420e821107fa0f9c2a885470a1a071c28985f101b2017c059854d0a1e419423f919b037a072414e8273032a0e1c2674273837a0d040e4c2730bfa231206cc1c90b6210740e381bb038202cc20c85510712084416280d8860308cc06342c58a8e08d4119819b053a031c04f89311bd20c8c280818516b1036628685050a2617c416282310136017c180829d018e304406c866c8603026c05784c7053a031c04f89311c761aac3ca89b511bd0b161fe83e7037a23ac71541c9897616c420c854d03920b14180885e858b16c420e8631071210642a885470c7a14141f3850d0a1e071c28982110be23044162827309024192162c5fd01260b1231ec5b108320e2c1c48481219918c62d8841d071214341088505038e144c20d850f09024194630462f808614ac88d85390ef644cc12c90471db216ec0eb86311a4915161fc907a832314bc8d785670a8a217a028c0d5229d013e8669063009e01440c8460b897612422f2c5df084116fe0f79082855b1dec3c2877d1db2) (ReplayFast.packedGroup 6 0x319c24f84cb194d006e25f816f08e2327c00d831b099612cc6538ca30c7e0cec6338165090e12fc6538c0b194a182479785ff1bde207c40c880d0eb20c1413e914a82df0d0400dc4bf032e006c0b7824d181505be20582790a7a05bc0cb81e31eb612fc0be84cb0992143c19284870c1206cc750817307d23ac2205c279097e102c2438ca4881712fc0f18f5b1816186c2658609064a37221b3c5a70e761fe479084f3240d0c56114829c85db077454e42e9a03a3d0c87242c1801608e215acc8d15423ea466542a983c2071213fc3e90c5d09c63118e6a84bb0fc4176424f865e126a126c2ef049d054621b89c08247109c24c40f182460542011c1eb01e10056011801483e30ba423d40bf86ce02fa073c1f104e101ee03d80e6831b16ec22b417583a2063206bc0d702e907d613f828b1bbd076e6f78e2104fa12aa0d5c3091c61068627181bc823b215c911410da346185430982c08213026c0fa882e81c3043412e8b2f161a04241908b0315b20c6c07081db165622bc45984e70dde28ca086c0e110cd042658680e116563ea451940e19632122458c8473164e097459784bf04d62c347ca876d1d7a28cc07082c90d4a2cb408c843d0bfe2b642d3880909ae07dc58183350629038625f826b0212186c519810d04f2129c12e8b2f161a3e543b787f10eea1c3c19686a5165217c415a863f24e6496c41380a101c10436573810d04ba2cbc25f826b161a3e543ba876b0e1e0cb458c9241146622bc1ff8473164e25640d084a7165249cc0ad8f8f023a028405b82a8823b3e543ba876b24e6056c7c784250142047415441a1897e09ac12e8b2f161a0cb49208fc90815043612e8b2f097e09ac5868f950eea1e9c19681091466186c3528b250042043431381a1216643fc050858d1dd504265968b19097e09ac0d58473164e28cc12e8b2f161a3e543ba876b0e1e0cb422684a7165217c415a927302b63e3c7e4925b089e17a40508d0b049a0422205c4a7165106ae1ff8b0d04ba2cbc45788b31466008405d85a50d4a0d247ca8627216648a428987750eda15642ab858701421e9c20590810dae1b6438c81ab0bf60ee22d4c4bf04d5097625e8b2b0b520d0c51984cb161a22bc4598fa904ba3f4c56c45a9899609ac58686b315ce0ca47c487750fa212f45958867016116561458dec8b0302e400ccd091e36155400c87c88acf02e40ee86b3245a16643b6855500333af400c82168a13169c37586f11d7a1ff424985c503ee18aa279c2190f61136e11c84f321350b3e1678b9723c6027a167cba917360b3c5e244a194fe04fc21e88db24be150a20ec3c108950f7e56582d716fd0f466318b0105a230e21e2c211042a1a3a06cc0d907250f0e36183c281db03b46d343c39b5600d46f243b383ba0e0204ad031012a072a097c4a10a120f4409781ca841b183c3c741838bfa1c6201fc285007d03a62e7803706c20a140748081079a0ecc2d4820d0ef6060c35181330e82136c2ca43818d520f1492c42ed8e4e160420e4251818e0a74498423f84f21d22117c62309f9079611f880e800704840008677053a1d22000cdc3000219dc0f280030ec604820f2c0010996131c33b80d70ce619bc2c28603045e21941e183810a5e082c2cf8251239609bc063816d1252488c60040018002180c10582ec8003165c000859305c900062638597045a000423d867701ae19cc33785930512239c38882090322049479b81e5018e0db40de809f02da0c8a000c4c70cee00041c0c5650c05089e53e8a9305a228e2090c267024208d43d14121844e19dc06b838102410ede0bb81b116f9089e11383b70cee0f7a1dbc565044f132c25e84c70ce619bc113852f0ace19dc2c282bf090e167c9128dd9018e0eda2fec5fb0c76178435183b92219032e43e80ca821b2c34519810d164917d601c9140856b2c3459782b5165117c65868b2f112a2ca22dfc5e30b7e237c2228d090f2916fe7e385bf16ba074453845e394ca2e6c6848c0a8b7f3f1c2cc8ba08b7323dc7358de91cd238ec3fa8e6489d308c447b448f89d2123a1a6c34d06920d2c61b45b1865a3f1a282c4bd089511ee00b85050a1a11ea2d4c5cf050a483a27acd8d2226360a274caef05ba2392247cb0718d104fe09f8ad120b509ae5bd826b158a12145c1426b84d613a424782c9149210dc40d8b7a891f13a42478ac509ea2d9c5bd82d1001a1dd43e88f1b149113d62478ac509d22dec27a881b1f8e0b5c18d825d248a2d6a27acb8d09d2138c24184f4891f2e342478b828b3b16e41dc44e997162e342448b8284d71aac13581d905ba48243ba87d109d22e2a135c47d170505160ef8144824312f413589008157048405544f789ee079a2c4cacb15820b6455d424f85863cda0cdc0b90335003e007824e836f003c0db4301801e0c0207ac00f01e900fe007803e89b7003c26d417f801e05fa22bc00f08ad115600784548af3003c75f456d801e3fca19cc00f0671157e00788168aa3003c785454d801e432a2a5c00f0de91366007867c89af003c81e44d5801e1f620dac00f0369134e00786ce881b003c38343f9801e1a221eec00f0fbd0f2e00787dc8773003c3eb42ad808614e415643b791f2473c9108c0a874722945bb86e2801f34cc1d183b70d0e13bc26b84d307720e84007847119790ee634384ef0a9a)) (q (ReplayFast.packedGroup 6 0x38aa1e0c3d907be0f02206c34f01721032213c0371b690e0e0ee8a4a864b169c192418183020e0a20bc4170afe109c54d43679c1e2072133c2671cd1005e00b8366805b005c01641af802e06ba136c01704d910a600b84408843005c2f24275802e09d20a5c0170295107600b85de86f7005c1bd40f9802e03e220dc0170835004600b8010861f005c187403b802e00ea1fbc0170af90f8600b88e8811b005c0464055802e01521efc01710b90f7600b885a87b3005c28f43bb8c7e17fc2ce923a87272b1c59a85ad16090e0625e84bb08f50d9e7bd830e86b7005c28685150726210c20e842086b3332c644838119850cbe40a877b07d2149c1b081ed0a2e155c197416782ce451a1a9c1df07ee12fc64441d383a649cc0b7832d07c23f2219fc00b00050cbe2da81828563045430283b90bae0ac20c1c58703050c462278ac285db10dc523417f80fa0fa4295817f0b650b1e64582c719910b2e2e68e648513428480984ce84cf39ac6ca8de9007e386a10fc52d093a41fa09ac0a50851033e0ee80b9065e0d6a055c09301560f2c16c8931114202ac06783cb05b224c40de8093037604d40f084371506087c550832106b61dd43e885af0992291a10fc4c7037904d631681bd03e206ec54e8c711796169c09a876d1d7a20240fb90450bf21a3434984d719960d0c1444135953a3fbc2728b85099a332a067c0ab019e0b741e540cf839202ae1a484bd090202ac16e86af164628c40678b010c8213943b68ad71d7a024c16480b90b4e124c1dc81f70bfe372c58d40cf89020b2404984bd01560b7451887631de6134458d85ff16461abc1a484350b4e45642548b1d0c7e0ee43b68f9509862b0a055ca9f097a3334240843522b202ac261831081571204590843522b212f425484c3198a333435481d906b61db41a48b87043e056c067882d026a134a049c4ad0156006c21b845b098210d4475401b8156006c04984cb11d9024e0558655095a006c0ee809305920b2c17681bb08b63f1c276831f0f9e189c1a98267067e026c1b342ed859605f4055801b0caa12b404982c9098223ac1ef86b318de189c1a9835904cd0b2e0558343012502ae32a850b0156120422d42678c6a2f32055c01b015623b47d984ac8157006c32a84ad097e116c05582ed0866132447540ab8caa0b240f180f1002e024c13380ab0499099e25f845b0166099a163c3111f8d006e00d8bba84cf12b40ef809b200e02bc475401b8caa169c133801b0596132c64384ad03be322c61f86010aee0b1c28542cb895a077c2d384b90a16454c25b88ea84cf169c64586ab187e18044d189a70caa12b4049857707ee2de41658c63066a099c285900d11d60eec64384a908b60614377911e877718fc0ad82a2859715dc2568c3f1916180435585a707ee2de40ac82a30c82323404982c924490a8e05c83dd0af21cfc151880884cf322c00b80930d5612b4164835305962de45dd83bb0b0a414c13343bb9776268c4d383bb07b10d4e00b83530a7a3cd21eccfd308b50bb616484bf07b23ed422d42a9838a0aa417643f783a207745bc43e58a6e14e473c43a387ee40d214bc287037901c6038859b00160a1c11682331c2e0a5c1d1407187ca002c11686190466385c14b807116ee091a30cc26707cb186470d82351b4a0f9470c4619850e1862089c3e31bd9021672b8e11010a37fa088c11102261b2a315c2ef06820f62314cc89187e322c17f8b0a8c4f318c63982d31871185e7358e671c56394c31183128c2300dc6e941f383e6184230acb9b15aa040c5a14613a3521112304c7c7180114ee19e853a85030cac7e341ef850207ba301cdcb0c061242139c00b04e517f6070810304d517ee2c7811c8beb0fd42ec433380fa0ccc76e45f18e4a400a110c07d14e60882214c4291b8d0b6e46782db0282497c8f2458987d22fc229ec2650c9e465c016452194fe10d421e43df895a02944768b7887830f0421043859b060a346ce42db870a162416d83de86b31acc05c8358889f113c591450f8a42369a284c1b50e7a124a24fc431093d13ce2c78d1a8957163c24fc4c901c10c9605c87790a260c943b6449b817616946eb8f92870717d46f2402187060084213843505ba2a3224cc5a70d56171223dc4a70f350c66763831888af18cc35d44519776206c5e5444f961616b4580441f8a721ffa20bc4350afd102e022841e87b3078c07888ad00de20aa199c58f0666176a1ebc5e701dd0f2e8088a9e83230a1c0c84387954a10dc6684109a4ba1c3c3b5810921f50d662849120867f10dc35980b90a12054219bc0b903a23e54196832f8eea159c3788f9e864b3af432182428623322c1968b86860b10d48f2405187ca01420b5ca7f085e05aa13ec6411f363d142fc824923fa0f2a12fc1590c8215e20d7c33704be461476681ae83eb3f0c06d41db8426105a035c32f00d506ce25581f503b5067e6d0828b1b6d065e44f83d91d4a0f5c74f417388a21dc20b7cf95033e20ba0b2c80916be090a035c6a7070e402a00dc01b097e01d4644401b803608ac25f8165067e329c0b7843905de302c0f1806b03820b242438ca5188e18048a5880b0e9a12fc623833b062209247e78471193d059625f816f08720bbc0b2416f802e05bc17788e882df05bc1cc835882df12fc0b2c48703c601ac6058c47194a) (ReplayFast.packedGroup 6 0x2e420684931e42054429f903f215e010429c807d0142148c09a80a8846b07641ae87710e0622647c2422d85da2e12110cb3f18de2e620d0c07d034108063318e3e81a720543bf87ed0f0a1ba43bd8ee507d214a4308904d209e1ebc0698c3083fb040c2d940e98b1e30ca01cc03901d107be1148ddc83a338d472886631c9d06c62ca8e728293181c64281b11915035e0a480d6830f061c65741cf863604bc123412b857204aa0d0c56f216d01260248832830f06847e34179806e369a0b3c0bb097a046605d85a91902061c64a8c970d46059c64780bb02f2020c38a848b089a038408c914282f3325c0c38c95090a03845de8167191e045c22686a30bfe2a2c1a780b90b4e097c6328335039e15e426a815b06d232440bc8c40839f02ec31f8546830f11fc05d4167817611cc64040ff81fe061a05dcbbd04022a2c64989a9135a02ec07081218b4e02e41a781df09ce22444dc8d0902421f243ea806100c63af479088090ade01f409a816582ba036428141358aa2134c69281110e49036605c80d8817704c42d38a8b0172324c358820103be26a44d6813509da26d485780bb131104d6545853f192503660ac815502c902ee3e485231d7a1d6479088090a72010c054c56f00fa00bc03380270dae1b6c77287190152095c2ed4083980229940b38b5701060ffc21780bb039e300c09a80a5094e036460541cf94ca059c5ab81d10106169421780bb097612bc6058c090d6213b43d2815b0faa0ddc2428ae30aa22fac5f98c07022e10345cd416781060ffc26484b30269020e5328083086e302c21a81fc8107020c2418c00810730040b3809f0d5624e4532848515c6075c16a81ef181611cc60385ff17360d3c05c85a7045a40fc24c85590aae088406f80610106073c39c873b0f720fe423084630ad61754288408381720d3c08b85ff03ae106469284630e461eec3df87b91dae1cec20684d50486020c2b583030445088637682210dd508b63fb87f304431ee475e822083df027c0b3848515c60b5457082c9228e1f343e487b91d7a07bc603822188c610640e7c1cf14c907be5328dcb03ee073e91f8b9a82cf300404f81cf15c607bc6058b9b228e1f3c76887c91d7a1f343dc8a6503ae059c03087d50d5624e449e80b90b4e054440482210aa2045401a837884431064231846d180d07be25d84a703dd07f625d8c0283df12f46018a65181e0e546018c09181e18fc53281ef055e2e6a0f7c4bf181504d66018a65181230141d587a10fe604d42f58c0e826b29946048c03180a0eac3d087c91e36302c3d486f3098a04d45ab41cf890a300204ecf1b0f961fc475a87c90eb21f5421b86a7069648e4817815916da1904414809d0cd2173c333840d09a602dc11041bd89962de40de84cb025e0c6c1768fc6837b132c5c24197868604be24184c7039e0bc40058c3b09961374325864f05d61adc32682f3097a079c22581bd08de04bc0cb41cf89c2006c143848d067d065e0b681970ce1072e3598324838b0b5c40d41b18d5a0ba201fc039007d04d60e88134829f0b740a7414d829a162a01cc03903dd06a60ee8352833712f400d407180e2387a0c8c4e30335003e302800e81eb00cc07a410b850a042a03dc033039d00d601a807a8247048c1de4177886246ea0a2c529119904f6264844a808f0d3c15282a70a11006e00d8273008d048621b80d99fea259a029c1b102ee0e0c1db4047850e000606c800109920364029800b027a085c0fb81450466011c090858507be027c7dc8323088a1cd446f414581b2240209ec0d9046604840058555018e16fa06cc4ef01b21204023876281b304840058e2a808f08cc090813d008e1b8c71d404788fe04f40058001008e0364347823303f904f623f8900808f11fc11985550242002c09e8901008d04f609085851832178c2e086c6824305140c88481027a11fc090413d84de1b8c09e8c8d16161f1c352846b08fe32143b18c8b0c0e1f9a09ec5850d6604f40e28b89164611ac2f38cc0827b04f423f8b20827b11ac23f8cbf027a2e1a0c8c6e30b0a24c40c282b50d660aa41e5846f090e072416b8191086e2e142008cbc8323291c2a78a9c828b12fc264800082431d8c1628a67183a24a4600809f0a3612a423583490ee21db460b8c15101a0eea06cc0d9050e3f9c24080d9050e051465b92330242161448d8459094607140ee8a30828b0364143847f1fcd048606c801b0b3611f420b40d984660a1c1d188f70016036423f84bb013e064413840d9850e16145338c19028a304a06bc4f7039501e610d85370ad1014e00083d50016085403c836d07f60fcc1e1823304a2392430b805308de03641c74079842a08cc005836d053a031c128838c8037166c000c2870001000e20780788003035c00580010006121c0c84001837a035c090800b0002006c2c9859704e9000600580008243002c09040d784e6035c11a822d04660afc143844b052e002c0238271013e065414440d7850e112c119822d052e002c023828710be035c0d442bf907a217c7d884db07ba15d415f40d78016404c06b86930d1614bc31b838d84e2027a144c289071906a64528e3a8197336416e80ca831306240d489b4830b061454442cd9ca20a2c6f242538ba2094c16b82cd14ed0f7e0058233008d09c61388e6686a30d446f0427184e2)))) (q (q (q (ReplayFast.packedGroup 6 0x77c0608b611576454c04e40c18182020c7d4802a818300ac0ef80c1174a454c2648b9e818300ac0ef80d9005d011e02380fb1e91027606c802b11aa23440908b3e808f3c6c3e58eb503be02740808160805f139c3e48ebd0fa21f542d391cf215a1ac47fb853f1e422024017833305f60bf420681b7008e04dc30f82e10eaa3492004c6b10b4e1c244dc85590c3e06dc2b585910fd23b9476c80c10446002405e8573092503061218241018207fa06fc5570b4642e2054c017041212441088dca805700ac0548c190906233a054c485183100ae5d080df14e2020c28d87730ff21db43ac8ebd0eea1bc40ee8349005603644a889530b4e02e43e2900f0e122024890802f043201f42b785230a72010c04d82c101c602a407484d3022a04442f840e99012010c03e802f02c9038e53880e9014a0d145ae40df94e2020c28d87730ff21acc06c903f174100ae06f80d91742169c538808303ba00ac2aa851b0eda3af40dc880881bf005c60c40dd802e363206cc0d911f2132406c80dd086e108c47c84af1856131c61980830d6607340b7815b0752037a06cc0d901bb037404f8a670912038a07ec4bb14ea020c2538a4101fa29a2071ca67050e108c47c8a71098e12bc53a8a6f010613240e688df0211037607184bb01ba038c25e8a7514d2020c25f8a41094e03f60e98a6e81c724c423688f9098e037407188f9095e29bc2648a750c7e29c40e681d511be1b12071c0dd11f212bc5378a750c7e29b42ff8a7101c6198c79e808281c71aac2de85b70c4a153440881a306d5037606c88f9095e020c21b80d9185623e43558423099207340ad80dd01bf006c1fe84c701361e5417c40dd98560ea40b784c71865036625d8083125210d406c809f097a309c25f826b048e11cc60f8f950ee220342ff876d03ba0d2406f8fc901b9037e2de85b70671036625f8435097a123406c84bb01c2309c13581cf08e63e5460f8775022e1c3c0ba842501bb129c61040d9886a023625d8c10810b079470040759b1201ce6f88e1103ca382a01dc56f0f5e20743f48e45200a37e200cc5a714fe02e41a780190dd61bc475e87fd092617141dc82a50c3e312200cca7f03ae02e416480df00be006401d8542808f169c05c834f008e0a8a036c8db04de169c53f80b9069e0b2419b8b1515e2229c451806d0c020c040ab856d1da21cec2c380dd01be028406c406d8b4e29fc1a78b1515e218041514037827e29fc5708343009a0d0446d900d006d013626f875f167900ee23e8654806f12ec21e4017874200dc00b8123074a0e74104822b007616f414383a5074200dc00b83d5042206ac104804d0246455c03a839d1cb2380403690c080770f54042803a809b0e841d280731c9100de1d2804d006e01ce1438020809b0a1c1d29157002e0f5401b807504220e741d081ab00e616f472c8427041214dc1ba8e010ffe1dec026861b0f0e3b6486481ff07fe0a7c0b54073874a0e841438211035600dc03a839d1cae39bc6d9881504121dec6ff806d8f0e3b640268541219207fc1ff842b085e0a7c0b58489044d00ee1fa8e5e80430f1c7274017842200841d0847d002e006c4374017811a11f400d807507420e94070801711f2059c16b81aa802f01d4046847d00e60e741d083a50076082400b403b874a0e8423e801b0355005e0b380e102d20b741688737002e049c01d4037850e0e847248db1006e0e741d2821100d90236108828700420e741d083a51c9236c401b806d90de185a010c3a1024611f403a84830e6e008402f80e101760fac35582dd038611b41c3403b823610dc53d402180da01d4046839d0742084471280e3091203f401d802081fb34741828341052a098429040e3811a0e841088e2500da01d41ce8169007608242418129024e0222046c3e3050e02340898e4701fa39041468e72811b0a1c0898287074a01b48ab83a10a3a1764046817d01c61c82000c19b0001048e7248123042a084413841239bd239ac1e687810fc2085473381231cd213a427d86630f31048e915800b08ee13f2085c21b0a7208246fe40fd833217d2065c47d019503de7248de91b2a394c10f8e6a8197032c07b40f3a05e092414c40db826a332c07984811645009e05280db0a2602d405b8ee1004d03ce0798131026a332c23f854881e703cc5508135199632343598235123212ec65940f3991a2f3c550806113be276c359851b0ee21ee440680f304f203f4666810b1982050c0a7811701de118491d85cd024611a2085c0fd199a03cc5e785a71542146c3b68ebd101207dc3b8880d0e9e1acc05c834f00c6075c09a8ccb094e04b46638c55034a04546e78355060e134c292815b021504b61718dca81fb04d423f8cca81e72f3c2d38aa10a361db475e88090ee21d3c80786b3069e075c4ef89db02a200ac91085230a7215bc079861b076a0ac460640f395422f3c80781d70b4e0544910856f0a361db475e8809005614e429180b90eea1bc406e807d183a07dc3b787710d66018403181351996277c4ed8ccd0cf60f5c62a8d2519821c9476d84a7025a1b2c088871b198e092407e815f08a603ca0a8c919196604d425d8cca826b2a8409a82c902a2017c2c08bce82a32a8444880b9179d04d6550843708bd010621b86b11f161f3c3fc8ed10f921d6475e87d502b6077c1a785a724be) (ReplayFast.packedGroup 6 0x2ed421b80b5176202dc051406b80d6038c5dc406b81ee2ecc0788bb514a603a400482f100d6427c5a040f781c62ee452980f1176a13245a08fb3176103c625e8bb901e212fc5a040f194a62ec47e284bb1765038e5d88a53097a038c5da40e994a62ed421b82811761037e0228be6810f021c2658b4e810f2f1405a808706360ca400482ef0539021e5e28fa9010d02d605a8141016a03a406f80f10d5a2b542658615020a03da05ac0e9010e0d0c05a40f1978a03a607484cb169e04940a382c9027e04345db831f08ea03c20a3c0df1035049607484cb169e00240a0889701e3131c5eb40e98996037c2038ab901d2050440d40e9810e037c2038fc710460c7c1648ad1021a2b4a06fc437010d02de05682ef244902b60228bc7010e10dc2038adf090a036a051c00905b2206a043ca5f008a2984043800914aa0b640518a3f112e131c52c40a3808a132c530408794be01145308a55099628fc05b8a5105c60434529831f1e7901160228a5f013a021c52c8a55014600ac16e916f099228fa051c045090a295a04ec1e114a9021e02286510faa1ddc0438a3f008a3e5452a4087808a297c04e80090ca21f543bb87cb0fe2163c353834114aa1c5c52980a31e0a00ac0f1862b073203c407480ad010d028e52a82c906b9027632887d50eee0dfc52a4045808a02745e280df014600241958fa881470bbc051814681bf011456e8bc510463ea41648869027e0c841d78bb6808b0494271843702ca2b548a387cd101a0114004814104aa037c2284045824a059404e8341008a427a0b2c437024a02740ef8407099203842c784f31036188c0f94125813a077c21b816501463c6c3ea8777024a05a436884e505a60b3c5d38399049905a60928ba90bba00240a3c24d028e0f82092c1e3024a0b0c83c4165886e077c16482ef001217a4898882301ef2eec06fc46d177d02de16990d8814702cc21c805f1121027604e8b4f168a2d0c21b8407090a2ae204ec06b1f662f1421b891101be3c6c3e487590f961fc40518167013a2eec5d88335090a02d6022829c813b3ecc5e280090bd212bc04e40a38d4e190419384f1105217dc8178669100a1cca04ec09d178101ae21986a701ee402c77080b7016a0294804818900d6077c7e887cb0f3a1f343dc858f09e626240f983ef07da1a0c2d083cd0ef61e1427e87871dd21eb437085e10fa60efc033846322be028a0b1c4731691057e2398bd082af2b7c55c8fc501c105465e6819701b5022616683e9033d00de01b8088829f2b84217829f1b4610646d640f98b1e036a036c0f90841006600c806c828704bc35b8389067a0dc209eca8917763424644413780362a743988c8903962f2a096cfb90d661ac465241298aae060a091c31b030e02ea090ce211c26396c736807d0815021672780851cdd046e2c088ce822f084c0464113866a002207bc1df03e903961a08008817f0334269813301ca058a032c3430011011e0ac86a5086e13ac0234045886e2f1456a82ff05c62ea201fc0f71c5500c61498e711bd600fc70e401f803e11da003c13107d62a4c44286b3090611b455a8ab105ba045c0e1814f0286003400380450ee21dd401880650f7220343d386d70dba118491d87ad0fc21bec2e6852500ee22249088eef017e100c212411185de0022084c22d09f104060c2862881fb12fc09e40fb836238c2074c29504f6002206cc5830a620f62063ce6f045e39ca04fc2990366002204ec4371e1102360638063853a0022015ca2f013a28f40158a25013e110c04680e1147219443ea87770862036440d8fef00c60b2416d84a1021a28b206cc08d01c2027c51c84310056289422189b9144d018e04e8a3d0056289404f8443011a038451c86510f963ad43e487c10036018c51b812f0a760c6c51683e721f5027e25e8a3d013b02340708063146e00ac51281d3145d02365178063146e00ac51284c7147a0cb425d801b147205bc9398fc70752026c21183fc810707247e3406380c6129c51c8431095e0382031c4b1147a289c0158a2500c628e4517832d1f46163c25480e080c712c451e802b144a16c4517402b8966018c25584bf1472127c51b863f097e28e40158009145e0fac1958f98805713240154063899628f2015c0e1097e28e42188a2f10360b2484f4009810600ac23e8008805f07741ae8771101a1ee438181171f2e48ec0a78461000e0114031855706fa069c777402b801212f406d802b001212fc5ac8fc5011900ae00484bd097e03f2004c009005607840414009801202745208a4f0b4e132c53a802f00550276041802b0012036404e809f080e28a42428a6681830894419409d801200ac06c85b114ea3ed4097402fa2a613245344009813a132c06c8083005603a404f8407018202743588fa910360c6c164802f00123fdc1108ec9159e193c02f8f39062e1214225822b1b610026074809f0182027432e808301b200ac0528009173d03a604e80830056038e097831b1f510306263809c8013077c78d80df1f52206c3e487cf0fa20c7c1698ebd0ff2002204ec083005602747d98ba512be256c92f8c27008212bc617409d805e030404e402f810600ac0ef86b101b22cfc014922d005e146a060c02b03be036424284c9173a15c44dc409d813a020c06c881b0055027604e85a70282120c5ce409d8056)) (q (ReplayFast.packedGroup 6 0x86401c803500e236046d08db7243202b488c8133212a1e14335845480e300341f488150f0a169c2dd86e900de090c39c873d1d7a1f443b684ed24120ec42f68369188d00d61b08009053609246c78de31bee028c6d4921903d600d407a40399b56394471a8de50e52392a018cdb31bd639c471f843f1c99008e118800905260c6c01c8023006201c2011c229004500e66da8d9b1a9e00e2018c3c70b7a00c2011c009040e11f41a1800d025a002414982e3066a0d34060839722ae008a060cdb50072366a011c0091d820a4c16480bf06e61dec3c3803101be0ffc22385ab07aa383c1b380231b6e04846ce402386e61dec27e85e10cbe187406080230189037e76088ff09fa03048648d451b0d03066d68de7065e3832018c0311b3102fe7608d911bf237947228e4d1b56394472583e51c1648640f58363034102f62de83e31bd6384473880a70a2d02de0288e4e80e3099c72440399bda39cc03880391c9d02d62de8e6a815b00342f6819d0055029e73782011ce102960b3900f0859028e71a8e4107d236a2050ca4703962de204ec5bd1b29021e06d8cc90bd20d62041cb850716330a03fc3d50a0a03e2037c0b9017a029a035c265018101a618880db07a21cc41d6810880c33e1c16e876d041e0e4a02ac1010376403c2048a9f0056041c53c404f888e4312026cb0b01062c7a023c2bd00a900b644888ce802718b40378069041207c402781270d261a64016801301b10066026848f14fe1a9432080cf003101161ea907b1b7d00be75e8492804f161c2c681f91819009619380b90b4e0d3c3528061004a1cf43b08821036e0914413836e804b1c3c0da813302c10036006802508fa2eea012c00d004a009c18d8a550d6201140518345067a2d0c017806a808b121c0068045178e009452a8437004e011c19d8b430d620c6c19a861504962f040048ad5031e12bc08c4045804a003452a86b1004e0c6c265833d168601ac0ac8d67098e02ea013c025004e01140068483177500be0ac8d67098e059a013c00d178e009409780b5001a12145dd402597860036013800d01e2021c01280b702690096013802501e2047456d4027804a009c01784bf157100be0128027005612f40be8104804f12f424284bf168a036c2428a57090a3f1407b4025804a009c25e847d179d009e01280f1026204740a0802709962d32013c0f10262047452e802717aa10d404391b50eea1dc43a7800d004a05041a1817d014a3c3c46488a106be2eb2013c0f1004a131c0a0402581e204c408e81d9069200940438a5d1256249c16e91b50ee21dd43b68bcb0e061c3c0138bd5005e2d3419684af17be056c0b7927324b601fc050846d017e3e5c5ed402f81e204c408e8025021a009e0788131023a009452e80871796003416e82790d663f1413b802f08da2f6a012c1d90d660d240128027013a3e547e2832d02b605bc93987710eda20b41b2807f01421c0c05682dd09762f2448b80bf1f2e057a056c0f101c50276078809d097e2d3a04ec025097612fc16e800d04f21acc5a2826b04ee00bc0b14027804e129c25f8b4a804f00947e2813e804b037c25f8a3f03a603ca006c0f1004e21a4004800d0ee22034012809d097a02b45a78b5104aa058c5a240ad897e02760788027026204740438bcb004a2d34434800d0ee22034004846d17b609540a8402581e2009c434800d0eea1bc43878131023a076400483290206009452e809d17aa10d40528f650929027601280f1004e04c408e800902060ca4434800d0eea1c3c257925b17bd009600480f1004e21a400687750e1e12f40128a5f17ce3f141278bd709522f82012c4bd004e00242f3802517ba11cc5e74025804e0024012860d027d009e092802701fe02b425e8613001228fc5a885e9013a09ac25483b3169502b60928027097a184c00480ff028e03a425e8a610d660b640568356828f1acc0928027097a184c00480ff05b20d5c3b787f1004a17a43a8813f8976129c5e940ff897a03c452f8b4f17ce3f14071c4bb17ad009e0788027010f2f8c04380a2804f002407882d9028e002409282d900a629744958927169a146c3b787f1004e2f542638be50bd21d4407140278a361dd437886b3086a009c0aa851b0eea1bc438783290d6610d405280ff004d04960788125097e04fc0a8c4cb0283028c5f2413f897e03c40228135890a2f2a092c0f1023a12fc56d411d816a028a078c0f109c6006c241861b14ae04745a28fb3026a054429d816d1f51047624180f10996011c2438ad714ae10dc40d81c505a200240d78baa821b13245ea41058976055a07bc4bb179103c60788483179503c625d80f109062f22079c4bb14b103c6078848314ad03c6078858f03ba10d47e2847f169a03cc004832b023903ce178909e81e3120c06d84bd179503a625d8bd881c712bc5ef40df894e296a056c775086a196204ec43503ba17ec5a84047814601ac0238bc7013a0c6c18e80df001102760238bc71f522982023c0a3013a01ac0718437015a24344888b43064e011c275911f15aa00243e482f30eb203ca071ca5515023cf204ec06b0c82038c52a809d064205dc2648a5881c7077c03586410146138c26480ad017605dc18d91ef01bf0bc414e40ad86423ea2051c0ad01bd01ae0358bb7014602b40788bb4814701ac5db8a53097a) (ReplayFast.packedGroup 6 0xb24001800504f2081c008805d0073003401c83291512268c4d38fd3191100e611680a0806b081c008403185e60c6c001800504f20b24238848100a608c401088b1095e131c04390d9029100861ea844b10dd000e1088003006a02bc0028279090a120c10385ef053e00d4026818122ae11f4236800302fa0b241188031072e00e401083e311ed00e61f580bb01c200e4904873702e60e1a018c04f00760ffc01884191b0e37e48478d44806b000c26480348077364c6fd8e5703ca391201ac00504f2121424182070bde0a7c1648003009a11f4236817d006a108c1cb8039007644bc2598097058100d64378035007100ee0028279090a120c10385ef053e0b24001804d22ae11f4236817d074e013c21180390a6a44bc20884b30326025c15b8073017e194c41b40398176038440d89ef13d62a9c66a8cd101de0032018cdff0832395a001c005000609e4103915703021214236847d0bde0a7c026823100220e1448182830492120c04d800d0b7a23dc1cb92190062131c02783ff008607940714031825a1e540c888de802338fc0248e348007001413c8207000617bc008829f00620132011d1571d82360c6ed8ded1bd636846f282ad102900460118397000a09e401e8003040e12142f784f7056e0ae4160808f0022003410c800504f217bc15b848509ee11f416485310072131c12e912f014900e600681c10166086413c85ef05720adc24284f704de120c23e839708460b2422b812d04ba0dec095859f04861cf475e87d10eda02c490487928047000c14180048007001413c820700460924114803d090a00ec001886f074e17f40a683fd0bde131c15b834710ea025401c403b9d82360c6ed8ded1bd636846f28ddd01a609fa001c485072e001413c9157004608a4760820708da17bc23e8483053e0ae4026803b0cba131c05f804f09fe000c8978366807709e414f84f7007a08a476082c9068e115c17b826906160c3400683f70b3e0d3c22383d500ea07b401d85ab07b602fc1b986bf0ef636cc0948078804700141148ec104f220dc8be850710ee008c40a865d0ef60d1c77290228047008c41b404d810a366a024cd8f1bee0ab41b9403984d20122011d17d0a0e21dc1f491d6800b0844002804d00120bc4011820705de132c07e80db03a20304036822b035201640158d9b027237b201ad157015a16f40284005806a013400482f1004605f41039157007239bc6cd8e691bda393c0338139000900e68ab817d0302008404085bd0b7100d60049157072e108c178802302fa081c16482ef006a39bc6cd8e011ce6393c73e803309de37b41f5872101be351c0f280a309f900d6103804d072e0024178802305de00d41719157084605f416484ef05360924006803900aa108c2778181013643c41ff804300d601c46ce8d83028a365a038d21900ee038a035ce5b1bce051472a40439b2237e40218e4480ab455c0668e4c8087010c03b403987d6455c01c40359c7e38d46c78df7008613bc07483eb07fe43c401a404d80120bc41a08023822209bc011804d00aa01ac036c0090456081c01080c500b30b8c164806d00b212f408090d9017a04da036c8871c7d01ae02680230a890156118804d809a008c004811105c6081c16491571d8221bc05b8577015a0d8402883750b7a16d43bd877f1b2a37f476c87ed03d614e420f90df0306036c3d784bd0686015202cc0db014e198c05a404d8046044410382c9009a108c004829b007a13bc83d84910892131c11c80c9043201ac02c404d801214c4211802302220b8c164831b05260d0c01e833109de41ec248844907e201b423384650826107400680d703d2054c31c812d04de036c02685d30b4e0b1c05c84d9187e206c62840238222008c038826f040e008404e80c59cde366c73480679c02010c0198e731c82455c004829b1bda09241e68785010a425427e86ff0dc20344873855f00cd02760108081013a16f471d8e6b0cc60b2c0fd40819bd639c40538e6701020f8c24b402180423922038c07122ae026c088826f040e108c1cb80c51cde366c7008e7d1c9e39cc06fcded006610143bd909509fa3b643108fdf21bd0316038802308fa04441cb842322ae081c0c080c5019a037c6c78d9d1b06198c04085cd1b2d037e004829b0492108c04d921901be0f5422383ff001a038c07480771bce396c33180810b9a395203bc5390fa601dc20c87910f0e02e437087e3092a42042ad83910dd903a66f18e431c6e1e2c20240e3a12237ea06fc00904b246b41ba877b0f021dfc76c87e10fda037c20f8d2521be0da405c86ed0929037e6fb818b1c0503366cc8deb1bfe39c472b80a724320f347ab90950ef61dfc35587870fda432411b849a818b002414d824903020e5c8ab826f040e0b246c88df91c8a393472883e503a248640f5822b018a382c1ea856f088e0ffc28885cd1c9503161b1822b001a382c11d856f0f5e1fa43c38ed902ba412428c8d2480e3008c1038071018101466d98d991bfe014473340c1a2ae00c405bcdb51b36380405b8e68806300c405685bd1c7636c46f4843f1cd502b61e38e4880e30e5c21180091d82455c011847d02220b8c1378207059201c47378db51c82366c6f68e01118239cc72c8e7d1c9e1c8415084fd212a028e066854a80e3455c137803980623b040048239001a))) (q (q (ReplayFast.packedGroup 6 0x71c01483c11fcd005e0088003042e080c00d80e50d1e0654307910f0012079c1148231006600a415d8531007a036401c802f22ea0aca009c00300c500460088003011900460088065002604b41148231063608240028009042a017c00d800d069e000c05486551c6238946d38e071bea38bc1b08527008a05e41ba807d03da15bc29c85bd047608f43bd8589103a22440c180cf1949004e11883c30c36004403280e502260c6c004800520ca000c0198249002600b403485c91c4a20c47194013800600440198249000a00241e2846f04620f0c30d8229041208541f5801b001a0d3c14f860f04b600a4887810f038e14c4010800f00260d6c1ec8533002e393472881ad1c95005e8ab831b06ea031c00b81ef1b4237942b786530d7e30c440e4017869e1e143c086ff0eae1ba43f082df1f0e1dd43b680171b6e36cc2f984fb0b96063200bc34f018601bc0da4011845208c402f801b001a00240018011003238c47128da71c0e005c0be8652802f002400282310006003402f831b0022006400d8e31042a38bc71285bd1b4e0fa429382291c0e00ec0dd80cf0c21004600e801700210076118801b000a008a00bc209000a002410a801b0006180c1e28143036500461188005078608a410a801b0006154c17b80110042455c07d82cd06ea1dec7728017051636dc35f8e12802f07bc8268da08023006c0084009890e0022009c4491fce399c0858e488013120400440119c6238946d386bf1c0d00260048011042a017c0018209011a001400685a7069e06ec0008003063608c4114800b002638c47178e25061237d40768da71c0e01fc2ac855706c220540f5856f0ef6060c40e401382f60b6429f8a888023001400480010262000c2408011022e00341058231004213d40098df50f6e3892008c00300220232009c17b0026160454f4011800a12040dd800d0006002418d800b0026001400081ab1c6201fc7178523042e04c4238805b0021004e0bd82d9000d002e64583cb019e2a7a004c00300c6121c0048215045208cc0018005002608cc0048215000608c4114800d069e00141e1800a8013000c032848101ca044c18d800d000a00242aa820b002e04b4029834f01b604242d3827d18c631c42cc80ab22dd005e1198009094a0014240823100424274001802d003a04c4238847901260042004c003013e10e479c806509021aec1188229046600340028217007a14c400b82bd001201042808098802f3b041a7800b8126003a003c5811511000e00582130005001600b800500a20232002c007000a01442b28555050e129407d84f5045208c4105800d069e015c04482cd004e28ec1cd801f01aa013a013c13104b20e6c90c4007890a014404f80050ac6019408980e50aca15541438031009a082c006803d069e015c0038029004e052c136857b073e0e6c18780cb007d015e06e80559bc238c47128e0702fe369a028c213000b0a1c00180050119006613c8018808f09e41c0403b84f200ea004c0470011000613c8000809f09e40a7401380260022026c315001101261c48008808709e4073404185ca002201cc41b001100de13c821c806b09e43b1403385320022018d057001100be1738008805b3184004402b84f2094a014c2630011009e1308008800b005c0024019a3ca02e40164005800a000c00c919b0d32183c0a1809e8033000c002865d046208a41a18ec1003212f40068485004d00667188e071b4e15bc7b98e24800b120c1148231000a09e4001847d22ae003424280271c0e37846d380190a1e389403e81fc804f046c8f240058906001200cd1570a1e06ac1cb8010800b00241a080048023363471384b51c490016114823100120cd418d848508fa0012003c00d063600dc00c40058d763b04001809f001a0d3c8ab8217001214c401e846d000a105415e8263008e0f64280800f000e0f2402b4007a25e09bc006821703ee108c1cb83db000e10ec2578011004e32942c08a94804f00347c38fc70eda4414017401184de027c12480610022009c09d83511bd5009e6cc86231b39004601588a316262c440208ac0801f38bc7188e071c66369c6f08e25065e13f2003c12d02ce03847e380cf000d00160068217040a0f4c21180191b1a381c6d38de11c5a389c71281ed00fa03ac03d40038422000c008800f000a09e401884bf0996036c0b8832b1512268c4d38c891fa60032008c003001e00441188023899200840914011897e003e0078011025e000c002827900650046007801100060014103827905ea0a7c16480231156017425e8038804738fc6c78e3503ca37da007c02300060c6c00880050592009c007846f05d6047c0de8029161630fc6448185226900a635990ab0eea1f4489f802b1e362c7a007c0230c36000c18d8011000a0b2406d86a5040e0bac2bb800d001e10243b8876d0e9600a46c18ded1bd6376c148828f0a460ed4155818c805309e41e780290056040c523402788fe008a007c5a70aee1a9413c86091616268c61f89a71bda37ac6ed8115001e009a011c00504f20044103831b00060b2401a81bb046200ec204802300420f3c2fe84c70052170a01dc1bb0c122c2c5bc917f191100d6002827900220bd414f8207000612f41188023009a03e425d85fc80671b8c018ce351b1e455c0198034802300c48ab81810902) (ReplayFast.packedGroup 4 0x8540038003046208cc00584ef0356024c8ac8dcb0c15003e23f8006801713bc4374007801200140078007006a000c7128de1011a000c0078009000a001c01a801b1c620044006831b046208a400a8da70116381a003c01301ca0c6c0328113045208c4002801b0042012c06d8003001200340088015001e0fac08484af16d6001c7188d8d1c4a369c703836100fa1afc2c6878d0c820092003c1bb0016005446e82dd000d005651881c90ace2c2a007c003011a003c30d8011003600341a78009000608c41148015003238c46c68de11b4e381c00b855502fe389200bcec1000a085c1028016803300dc2c0802a802f006c010823f1c4a38bc1898e26802b08a4118831b002200241f5801b001a000c00280150aaa1584105813d004200f422e81870b3208340df85c71fcd005600e82310022003c01e8003042e080c307910f045200240f3801b0c1e466c2a98015085220cc18c81950d1e06cc06c80910085003e0018063000a006c02480db00120fac006831b046208a408980e5002e00840078555027a061c2cc8f87095e108c3ba83fd1e7a1dac041400f80223b0400d800d069e002400180050066003c1248068802f0014001831b001a006c008846f046200241f5860f221e11e400b85550aba1584105813d0042117482881870b32)) (q (ReplayFast.packedGroup 2 0x1c00480030016003c01a8e251b4e381c718807d0a5616cc0be8046801b000c046800f0022001c006834f0012000c0028231045208cc00580130aaa005402a8d8c802b024c8ac81db0c15004e00382330006004c27781aa802700141188233000e002c007800909764562008c00300c6003c10480050012) (ReplayFast.packedGroup 0 0x1808d045208c400680050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26390 : (runProg 6 (evenMask 217) (s26390,get4 s26390 0) p26390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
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
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  intro h18 h36 h56 h82 h84 h86 h88 h106 h108 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26390 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3842,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z951 84),Z4676,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1978,(R (R Z5532 u36 36) u96 96),Z1978,Z1978⟩,⟨(R u63 Z3025 63),(R (R Z7186 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4030 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1294,(R (R Z4838 u72 72) u96 96),Z1294,Z1294⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z5708 u36 36) u96 96),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3237 63),Z7567,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z470,(R Z4314 u87 87),Z470,Z470⟩,⟨Z1465,(R Z4992 u36 36),Z1465,Z1465⟩,⟨(R u49 Z2520 49),(R (R Z6036 u18 18) u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3432⟩,⟨⟨Z677,Z4464,Z677,Z677⟩,⟨Z1797,(R Z5147 u96 96),Z1797,Z1797⟩,⟨(R u113 Z2745 113),(R (R Z6714 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1046 u22 22),Z4730,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2029,Z5554,Z2029,Z2029⟩,⟨Z3082,(R (R (R Z7226 u18 18) u82 82) u122 122),Z3082,Z3082⟩⟩,⟨⟨Z258,Z4076,Z258,Z258⟩,⟨Z1343,(R (R Z4867 u36 36) u72 72),Z1343,Z1343⟩,⟨(R u110 Z2330 110),(R Z5742 u96 96),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3264,(R (R Z7696 u98 98) u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z539 79),(R Z4348 u87 87),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1504,(R Z5019 u36 36),Z1504,Z1504⟩,⟨Z2541,(R (R Z6174 u18 18) u82 82),Z2541,Z2541⟩,Z3500⟩,⟨⟨(R u15 Z728 15),Z4510,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 Z1862 108),(R Z5427 u87 87),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u63 (R u56 Z2808 56) 63),(R (R (R Z6884 u18 18) u74 74) u82 82),(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3923,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1151 u24 24),(R Z4754 u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2067,(R Z5599 u96 96),Z2067,Z2067⟩,⟨(R u63 Z3128 63),(R (R Z7246 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4106,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1389,(R Z4910 u96 96),Z1389,Z1389⟩,⟨(R u110 Z2388 110),(R Z5778 u36 36),(R u110 Z2388 110),(R u110 Z2388 110)⟩,Z3319⟩,⟨⟨(R Z589 u44 44),(R Z4384 u36 36),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u86 Z1543 86),(R Z5090 u87 87),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u49 Z2610 49),(R (R Z6207 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3553⟩,⟨⟨(R u79 Z748 79),(R Z4548 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1900,(R (R Z5459 u87 87) u96 96),Z1900,Z1900⟩,⟨(R u56 (R Z2882 u24 24) 56),Z6975,(R u56 (R Z2882 u24 24) 56),(R u56 (R Z2882 u24 24) 56)⟩,Z3733⟩⟩,⟨⟨⟨Z146,(R Z3994 u72 72),Z146,Z146⟩,⟨Z1264,(R (R Z4812 u72 72) u87 87),Z1264,Z1264⟩,⟨(R Z2212 u44 44),Z5652,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3188,(R (R Z7270 u18 18) u82 82),Z3188,Z3188⟩⟩,⟨⟨(R Z379 u24 24),(R Z4146 u96 96),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1418 u20 20),Z4966,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5886 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3359⟩,⟨⟨(R u15 Z632 15),Z4420,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5114,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2688 84),(R Z6535 u98 98),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3595⟩,⟨⟨(R u15 Z768 15),(R Z4588 u36 36),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1934,(R Z5501 u87 87),Z1934,Z1934⟩,⟨Z2966,(R (R (R Z7041 u18 18) u74 74) u82 82),Z2966,Z2966⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4688,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2001,(R Z5537 u96 96),Z2001,Z2001⟩,⟨(R u63 Z3037 63),(R (R Z7191 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4036 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1301,(R (R (R Z4849 u36 36) u72 72) u96 96),Z1301,Z1301⟩,⟨(R u108 Z2285 108),(R (R Z5713 u36 36) u96 96),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3247 63),Z7636,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4322 u87 87),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1473,Z5001,Z1473,Z1473⟩,⟨(R u113 Z2528 113),(R Z6079 u105 105),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3451⟩,⟨⟨(R Z693 u46 46),(R Z4472 u96 96),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1809,(R Z5156 u36 36),Z1809,Z1809⟩,⟨(R u56 Z2756 56),(R (R Z6749 u18 18) u82 82),(R u56 Z2756 56),(R u56 Z2756 56)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4737 u72 72),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2034,Z5562,Z2034,Z2034⟩,⟨(R Z3095 u44 44),(R (R Z7230 u18 18) u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4080 u96 96),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1355,(R Z4874 u72 72),Z1355,Z1355⟩,⟨(R u110 Z2376 110),(R Z5752 u96 96),(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u63 Z3268 63),Z7715,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4354 u87 87),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1512,Z5024,Z1512,Z1512⟩,⟨(R u49 Z2546 49),(R (R Z6188 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3517⟩,⟨⟨(R u15 Z732 15),(R Z4517 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,(R (R Z5432 u87 87) u96 96),Z1871,Z1871⟩,⟨(R u63 Z2820 63),(R (R Z6906 u18 18) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3950,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1235,(R Z4759 u72 72),Z1235,Z1235⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z5606 u96 96),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u127 Z3151 127),(R (R (R Z7250 u18 18) u82 82) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4118,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1394,Z4917,Z1394,Z1394⟩,⟨(R u110 (R u106 Z2392 106) 110),(R Z5784 u36 36),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,Z3324⟩,⟨⟨(R u108 Z601 108),Z4398,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5096 u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),(R (R (R Z6212 u18 18) u82 82) u105 105),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3561⟩,⟨⟨(R u79 Z754 79),(R Z4556 u36 36),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1913,(R (R Z5464 u36 36) u87 87),Z1913,Z1913⟩,⟨Z2912,(R Z6991 u122 122),Z2912,Z2912⟩,Z3758⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4002 u72 72),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1273,(R Z4817 u72 72),Z1273,Z1273⟩,⟨(R Z2241 u105 105),(R Z5661 u96 96),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R Z3200 u46 46),(R (R Z7276 u18 18) u82 82),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u1 Z414 1),Z4154,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1428 84),Z4971,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z5960 u74 74),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,Z3380⟩,⟨⟨(R u79 Z645 79),(R Z4430 u36 36),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5123,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,Z6576,Z2700,Z2700⟩,Z3604⟩,⟨⟨Z811,Z4602,Z811,Z811⟩,⟨Z1943,Z5509,Z1943,Z1943⟩,⟨Z2978,(R (R (R Z7046 u18 18) u74 74) u82 82),Z2978,Z2978⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4696,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2007,(R Z5542 u36 36),Z2007,Z2007⟩,⟨(R u127 Z3056 127),(R (R Z7199 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4048 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1314 u18 18),(R (R Z4854 u72 72) u96 96),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u108 Z2293 108),(R Z5720 u96 96),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3252 127),(R (R Z7651 u98 98) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4327 u87 87) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1494,(R Z5007 u96 96),Z1494,Z1494⟩,⟨(R u113 Z2532 113),(R (R (R Z6103 u18 18) u74 74) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3458⟩,⟨⟨(R u110 Z706 110),Z4482,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1814,Z5168,Z1814,Z1814⟩,⟨(R Z2778 u22 22),(R (R (R Z6754 u18 18) u82 82) u98 98),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4741 u36 36) u72 72),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u56 Z2044 56),Z5582,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u108 Z3114 108),(R (R Z7236 u18 18) u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z295 u72 72),Z4086,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1364,(R Z4890 u72 72),Z1364,Z1364⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z5759 u36 36),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u63 (R u56 Z3272 56) 63),(R Z7732 u122 122),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨Z565,(R Z4364 u87 87),Z565,Z565⟩,⟨(R Z1521 u22 22),Z5032,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u122 122),(R (R (R Z6194 u18 18) u82 82) u98 98),(R (R (R Z2593 u82 82) u98 98) u122 122),(R (R (R Z2593 u82 82) u98 98) u122 122)⟩,Z3524⟩,⟨⟨(R u15 Z736 15),(R Z4522 u96 96),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1885,(R (R Z5443 u87 87) u96 96),Z1885,Z1885⟩,⟨(R u127 Z2849 127),(R (R Z6910 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3966,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1245,(R (R Z4800 u72 72) u87 87),Z1245,Z1245⟩,⟨Z2099,(R Z5613 u36 36),Z2099,Z2099⟩,⟨(R u127 Z3162 127),(R (R (R (R Z7256 u18 18) u82 82) u98 98) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z360,Z4133,Z360,Z360⟩,⟨Z1400,(R Z4953 u87 87),Z1400,Z1400⟩,⟨Z2401,Z5803,Z2401,Z2401⟩,Z3328⟩,⟨⟨(R Z612 u74 74),Z4405,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5101 u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R (R Z6226 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3578⟩,⟨⟨(R u15 Z760 15),(R Z4572 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1922,(R Z5475 u87 87),Z1922,Z1922⟩,⟨(R u49 Z2926 49),Z7009,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3762⟩⟩,⟨⟨⟨Z182,(R (R Z4010 u36 36) u72 72),Z182,Z182⟩,⟨Z1283,(R Z4822 u72 72),Z1283,Z1283⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5668 u36 36),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u110 Z3213 110),(R (R (R Z7291 u18 18) u82 82) u122 122),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u1 Z426 1),Z4170,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u84 Z1435 84),(R Z4980 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u110 (R u108 Z2492 108) 110),(R Z5992 u98 98),(R u110 (R u108 Z2492 108) 110),(R u110 (R u108 Z2492 108) 110)⟩,Z3397⟩,⟨⟨(R u79 Z656 79),Z4438,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1735 u36 36),Z5129,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6607 u105 105),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4608,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u110 Z1952 110),Z5519,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R Z2988 u42 42),(R (R Z7173 u18 18) u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z4714,Z1023,Z1023⟩,⟨Z2024,(R Z5547 u36 36),Z2024,Z2024⟩,⟨Z3068,(R (R (R Z7217 u18 18) u82 82) u98 98),Z3068,Z3068⟩⟩,⟨⟨Z244,Z4068,Z244,Z244⟩,⟨(R (R (R Z1338 u74 74) u82 82) u122 122),(R (R Z4859 u36 36) u72 72),(R (R (R Z1338 u74 74) u82 82) u122 122),(R (R (R Z1338 u74 74) u82 82) u122 122)⟩,⟨(R Z2316 u46 46),(R Z5728 u96 96),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u127 Z3257 127),(R Z7672 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4334 u87 87),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1499,(R Z5012 u36 36),Z1499,Z1499⟩,⟨(R u113 Z2536 113),(R (R Z6147 u74 74) u105 105),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3464⟩,⟨⟨(R u110 Z717 110),Z4498,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1850,(R Z5419 u87 87),Z1850,Z1850⟩,⟨(R u86 Z2798 86),(R (R Z6761 u18 18) u82 82),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3903,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4747 u72 72),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2052 u36 36),(R Z5588 u36 36),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3124,(R (R Z7240 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z308 15),Z4098,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1371,(R Z4906 u87 87),Z1371,Z1371⟩,⟨(R u110 Z2384 110),(R Z5767 u36 36),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3293 127),(R (R Z7748 u98 98) u105 105),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z576,(R Z4377 u96 96),Z576,Z576⟩,⟨Z1533,Z5047,Z1533,Z1533⟩,⟨(R u49 Z2598 49),(R (R Z6200 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3539⟩,⟨⟨(R u79 Z743 79),(R Z4536 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1893,(R Z5453 u87 87),Z1893,Z1893⟩,⟨(R u56 Z2865 56),Z6921,(R u56 Z2865 56),(R u56 Z2865 56)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3978 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1259,(R (R Z4804 u72 72) u87 87),Z1259,Z1259⟩,⟨(R Z2108 u42 42),Z5623,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3166 127),(R (R Z7263 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z375,Z4138,Z375,Z375⟩,⟨Z1407,(R Z4957 u87 87),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5833,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3352⟩,⟨⟨(R u15 Z621 15),Z4415,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1629,(R Z5105 u36 36),Z1629,Z1629⟩,⟨(R u56 Z2658 56),(R (R (R Z6231 u18 18) u82 82) u122 122),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3589⟩,⟨⟨(R u15 Z764 15),(R Z4584 u36 36),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1927,(R Z5480 u87 87),Z1927,Z1927⟩,⟨(R u49 Z2932 49),(R Z7021 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3767⟩⟩,⟨⟨⟨Z194,(R Z4018 u72 72),Z194,Z194⟩,⟨Z1288,(R (R Z4828 u36 36) u72 72),Z1288,Z1288⟩,⟨(R u108 Z2277 108),Z5678,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R Z3225 u122 122),(R Z7353 u98 98),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R (R Z455 u74 74) u105 105),Z4182,(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,⟨Z1452,Z4987,Z1452,Z1452⟩,⟨(R u49 Z2509 49),Z6023,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3413⟩,⟨⟨(R u79 Z660 79),Z4452,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1786 u36 36),(R (R Z5138 u36 36) u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2733 113),(R Z6652 u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3620⟩,⟨⟨Z935,Z4634,Z935,Z935⟩,⟨(R u110 Z1965 110),Z5523,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z3018,(R (R (R Z7178 u18 18) u82 82) u98 98),Z3018,Z3018⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3843,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z952 84),Z4678,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1984,(R Z5533 u96 96),Z1984,Z1984⟩,⟨(R u63 Z3030 63),(R (R (R Z7187 u18 18) u82 82) u122 122),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4032 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1295,(R (R Z4839 u36 36) u72 72),Z1295,Z1295⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z5709 u36 36) u96 96),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u63 Z3238 63),Z7585,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z471,(R Z4316 u87 87),Z471,Z471⟩,⟨Z1467,Z4993,Z1467,Z1467⟩,⟨(R u49 Z2524 49),(R Z6063 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3434⟩,⟨⟨Z682,Z4466,Z682,Z682⟩,⟨Z1798,(R Z5148 u36 36),Z1798,Z1798⟩,⟨Z2750,(R (R (R Z6731 u18 18) u74 74) u82 82),Z2750,Z2750⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1048 u22 22),Z4732,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2030,Z5555,Z2030,Z2030⟩,⟨Z3086,(R (R Z7227 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨Z260,(R Z4077 u96 96),Z260,Z260⟩,⟨Z1349,(R Z4868 u72 72),Z1349,Z1349⟩,⟨(R u110 Z2331 110),(R Z5743 u96 96),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u63 Z3265 63),Z7705,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4350 u87 87),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1506,(R Z5020 u36 36),Z1506,Z1506⟩,⟨(R u49 Z2542 49),(R (R Z6176 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3501⟩,⟨⟨(R u15 Z729 15),(R (R Z4513 u36 36) u96 96),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1863,(R Z5429 u87 87),Z1863,Z1863⟩,⟨(R u63 (R u56 Z2811 56) 63),(R (R Z6901 u18 18) u82 82),(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3931 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1153 u24 24),(R Z4756 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2078 u72 72),(R Z5600 u96 96),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u63 Z3136 63),(R (R (R Z7247 u18 18) u82 82) u122 122),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4108,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1390,(R Z4911 u36 36),Z1390,Z1390⟩,⟨(R u110 Z2389 110),(R Z5779 u36 36),(R u110 Z2389 110),(R u110 Z2389 110)⟩,Z3320⟩,⟨⟨(R Z590 u44 44),Z4386,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u86 Z1544 86),(R (R Z5091 u87 87) u96 96),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u113 Z2621 113),(R (R Z6208 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3555⟩,⟨⟨(R u79 Z749 79),(R Z4550 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1901,(R (R Z5460 u87 87) u96 96),Z1901,Z1901⟩,⟨(R u56 (R Z2883 u24 24) 56),Z6980,(R u56 (R Z2883 u24 24) 56),(R u56 (R Z2883 u24 24) 56)⟩,Z3735⟩⟩,⟨⟨⟨Z152,(R Z3996 u72 72),Z152,Z152⟩,⟨Z1265,(R Z4813 u72 72),Z1265,Z1265⟩,⟨(R Z2214 u44 44),(R (R Z5653 u36 36) u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3195,(R (R (R Z7271 u18 18) u82 82) u122 122),Z3195,Z3195⟩⟩,⟨⟨Z406,(R Z4148 u96 96),Z406,Z406⟩,⟨(R u84 Z1422 84),(R Z4968 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2454,(R Z5915 u98 98),Z2454,Z2454⟩,Z3372⟩,⟨⟨(R u15 Z633 15),Z4422,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5116 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2689 84),(R Z6537 u98 98),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3596⟩,⟨⟨(R u79 Z785 79),Z4590,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1936,(R Z5504 u87 87),Z1936,Z1936⟩,⟨Z2969,(R (R (R Z7042 u18 18) u74 74) u82 82),Z2969,Z2969⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4690,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2002,(R Z5538 u96 96),Z2002,Z2002⟩,⟨(R u127 Z3045 127),(R (R (R Z7192 u18 18) u82 82) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4042 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,(R (R Z4850 u72 72) u96 96),Z1304,Z1304⟩,⟨(R u108 Z2286 108),(R (R Z5715 u36 36) u96 96),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u127 Z3248 127),(R Z7644 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4324 u87 87),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1479,(R (R Z5002 u36 36) u96 96),Z1479,Z1479⟩,⟨(R u113 Z2529 113),Z6094,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3452⟩,⟨⟨(R Z694 u46 46),(R Z4474 u36 36),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1810,Z5161,Z1810,Z1810⟩,⟨Z2761,(R (R Z6751 u18 18) u82 82),Z2761,Z2761⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4738 u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u56 Z2038 56),Z5577,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R Z3096 u44 44),(R (R Z7231 u18 18) u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4082 u36 36),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1356,(R Z4879 u72 72),Z1356,Z1356⟩,⟨(R u110 Z2377 110),(R Z5753 u36 36),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 (R u56 Z3269 56) 63),Z7716,(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4355 u87 87),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1513,Z5025,Z1513,Z1513⟩,⟨(R u49 Z2547 49),(R (R Z6190 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3519⟩,⟨⟨(R u15 Z733 15),(R Z4518 u96 96),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1873,(R (R Z5433 u36 36) u87 87),Z1873,Z1873⟩,⟨(R u63 Z2821 63),(R (R (R Z6907 u18 18) u82 82) u98 98),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3954,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1236,(R Z4764 u72 72),Z1236,Z1236⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5607 u96 96),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u127 Z3152 127),(R (R (R (R Z7251 u18 18) u82 82) u98 98) u105 105),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4120,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1395,Z4919,Z1395,Z1395⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z5785 u36 36),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,Z3325⟩,⟨⟨(R u108 Z609 108),Z4400,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5097 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z6222 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3566⟩,⟨⟨(R u79 Z757 79),(R Z4560 u36 36),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1918,(R (R Z5469 u36 36) u87 87),Z1918,Z1918⟩,⟨(R u49 Z2914 49),(R Z6993 u98 98),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3759⟩⟩,⟨⟨⟨Z176,(R Z4004 u72 72),Z176,Z176⟩,⟨Z1274,(R Z4818 u72 72),Z1274,Z1274⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5662 u96 96),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R Z3201 u46 46),(R (R (R Z7277 u18 18) u82 82) u122 122),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u1 Z415 1),Z4158,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u84 Z1429 84),Z4975,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2478 u46 46),(R (R Z5962 u18 18) u82 82),(R Z2478 u46 46),(R Z2478 u46 46)⟩,Z3392⟩,⟨⟨(R u79 Z646 79),(R Z4432 u36 36),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5125,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2705 49),(R Z6579 u105 105),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4605,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1945 u46 46),(R Z5510 u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2980,(R (R (R Z7050 u18 18) u74 74) u82 82),Z2980,Z2980⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4702,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2010,(R Z5543 u36 36),Z2010,Z2010⟩,⟨(R u127 Z3057 127),(R (R (R Z7201 u18 18) u82 82) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4052,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1315,(R (R Z4855 u72 72) u96 96),Z1315,Z1315⟩,⟨Z2295,(R Z5721 u96 96),Z2295,Z2295⟩,⟨(R u127 Z3253 127),Z7660,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4328 u87 87) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1495,(R Z5008 u96 96),Z1495,Z1495⟩,⟨(R u113 Z2533 113),(R (R (R Z6104 u18 18) u74 74) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3460⟩,⟨⟨(R u110 Z707 110),Z4490,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1815,Z5189,Z1815,Z1815⟩,⟨(R u86 Z2788 86),(R (R Z6755 u18 18) u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3894 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4742 u72 72),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2045,Z5583,Z2045,Z2045⟩,⟨(R u108 Z3116 108),(R (R (R Z7237 u18 18) u82 82) u122 122),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z300,Z4087,Z300,Z300⟩,⟨Z1366,(R Z4894 u72 72),Z1366,Z1366⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z5760 u36 36),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u63 (R u56 Z3273 56) 63),(R Z7733 u98 98),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨Z567,(R Z4366 u87 87),Z567,Z567⟩,⟨(R Z1525 u22 22),Z5034,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2594,(R (R (R Z6195 u18 18) u82 82) u98 98),Z2594,Z2594⟩,Z3525⟩,⟨⟨(R u15 Z737 15),(R Z4530 u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1886,(R Z5445 u87 87),Z1886,Z1886⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6914 u18 18) u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3971,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1247,(R (R Z4801 u72 72) u87 87),Z1247,Z1247⟩,⟨Z2102,(R Z5615 u36 36),Z2102,Z2102⟩,⟨(R u127 Z3163 127),(R (R Z7258 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z364,Z4134,Z364,Z364⟩,⟨Z1401,(R Z4954 u87 87),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5807,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3335⟩,⟨⟨Z618,Z4407,Z618,Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5102,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,(R (R Z6227 u18 18) u82 82),Z2645,Z2645⟩,Z3579⟩,⟨⟨(R u15 Z761 15),(R Z4574 u36 36),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,(R Z5476 u87 87),Z1923,Z1923⟩,⟨(R u49 Z2927 49),Z7014,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4012 u36 36) u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1285,(R Z4824 u72 72),Z1285,Z1285⟩,⟨(R u108 Z2273 108),(R Z5670 u36 36),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u110 Z3217 110),(R (R (R Z7292 u18 18) u82 82) u122 122),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z429,Z4172,Z429,Z429⟩,⟨(R u84 Z1440 84),(R Z4981 u36 36),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u110 (R u108 Z2493 108) 110),Z5995,(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,Z3399⟩,⟨⟨(R u79 Z657 79),Z4446,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5134,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2727 113),Z6619,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4614,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u110 Z1958 110),Z5520,(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R Z2989 u42 42),(R (R Z7175 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1037,Z4716,Z1037,Z1037⟩,⟨Z2025,(R Z5549 u36 36),Z2025,Z2025⟩,⟨Z3071,(R (R Z7220 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z247,Z4070,Z247,Z247⟩,⟨(R (R (R Z1339 u74 74) u82 82) u122 122),(R (R Z4860 u36 36) u72 72),(R (R (R Z1339 u74 74) u82 82) u122 122),(R (R (R Z1339 u74 74) u82 82) u122 122)⟩,⟨(R Z2318 u46 46),(R Z5730 u96 96),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3259 127),(R Z7689 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4336 u87 87),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1500,(R Z5015 u36 36),Z1500,Z1500⟩,⟨(R u113 Z2537 113),(R Z6159 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3465⟩,⟨⟨(R Z718 u74 74),Z4500,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u108 Z1852 108),(R (R Z5420 u87 87) u96 96),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u86 Z2799 86),(R (R Z6762 u18 18) u82 82),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3915 u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1141,(R Z4749 u72 72),Z1141,Z1141⟩,⟨Z2057,Z5589,Z2057,Z2057⟩,⟨(R u63 Z3125 63),(R (R Z7241 u18 18) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4100,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1381,Z4907,Z1381,Z1381⟩,⟨(R u110 (R u106 Z2385 106) 110),(R Z5774 u36 36),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7752 u98 98),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z579,(R Z4378 u96 96),Z579,Z579⟩,⟨(R u86 Z1534 86),Z5052,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2607 49),(R (R Z6202 u18 18) u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3540⟩,⟨⟨(R u79 Z744 79),(R Z4538 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1894,(R (R (R Z5454 u36 36) u87 87) u96 96),Z1894,Z1894⟩,⟨(R u56 Z2870 56),Z6923,(R u56 Z2870 56),(R u56 Z2870 56)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3980 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1260,(R (R Z4808 u72 72) u87 87),Z1260,Z1260⟩,⟨Z2203,Z5630,Z2203,Z2203⟩,⟨Z3175,(R (R (R Z7264 u18 18) u82 82) u122 122),Z3175,Z3175⟩⟩,⟨⟨(R Z376 u24 24),Z4140,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1410,(R Z4962 u87 87),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5834,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3353⟩,⟨⟨(R u15 Z622 15),Z4417,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1630 u24 24),Z5106,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R (R Z6232 u18 18) u82 82) u122 122),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3591⟩,⟨⟨(R u15 Z765 15),(R Z4585 u36 36),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1928,(R Z5495 u87 87),Z1928,Z1928⟩,⟨(R u113 Z2953 113),(R (R (R Z7037 u18 18) u74 74) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4020 u72 72),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1289,(R Z4829 u72 72),Z1289,Z1289⟩,⟨(R u108 Z2278 108),Z5679,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3233 63),(R Z7354 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z460,Z4184,Z460,Z460⟩,⟨Z1455,Z4989,Z1455,Z1455⟩,⟨(R u49 Z2511 49),(R Z6031 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3417⟩,⟨⟨Z669,Z4454,Z669,Z669⟩,⟨(R Z1787 u36 36),(R Z5139 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2738 113),(R Z6663 u105 105),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3632⟩,⟨⟨Z937,Z4636,Z937,Z937⟩,⟨(R u110 Z1970 110),Z5528,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u63 Z3019 63),(R (R Z7179 u18 18) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3847,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z969 u87 87),Z4680,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1989,(R Z5534 u96 96),Z1989,Z1989⟩,⟨(R u63 Z3031 63),(R (R Z7189 u18 18) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4033 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1298,(R Z4840 u72 72),Z1298,Z1298⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z5711 u36 36) u96 96),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u63 Z3242 63),Z7586,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z476,(R Z4318 u87 87),Z476,Z476⟩,⟨Z1470,Z4994,Z1470,Z1470⟩,⟨(R u113 Z2525 113),Z6070,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3437⟩,⟨⟨Z688,Z4468,Z688,Z688⟩,⟨Z1801,(R Z5153 u36 36),Z1801,Z1801⟩,⟨Z2753,(R Z6736 u74 74),Z2753,Z2753⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1057 86),(R Z4733 u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2032,Z5557,Z2032,Z2032⟩,⟨(R Z3092 u44 44),(R (R (R Z7228 u18 18) u82 82) u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z262,(R Z4078 u96 96),Z262,Z262⟩,⟨Z1350,(R Z4870 u72 72),Z1350,Z1350⟩,⟨(R Z2347 u105 105),(R Z5748 u96 96),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u63 (R u56 Z3266 56) 63),Z7710,(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4352 u87 87),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1507,Z5021,Z1507,Z1507⟩,⟨(R u49 Z2543 49),(R (R Z6182 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3505⟩,⟨⟨(R u15 Z730 15),(R (R Z4514 u36 36) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u108 Z1864 108),(R Z5430 u87 87),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u63 (R u56 Z2814 56) 63),(R (R Z6904 u18 18) u82 82),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3938,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1154 u24 24),(R (R Z4757 u72 72) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z5602 u96 96),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u63 Z3137 63),(R (R (R Z7248 u18 18) u82 82) u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4114,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1392,Z4912,Z1392,Z1392⟩,⟨(R u110 Z2390 110),(R Z5781 u36 36),(R u110 Z2390 110),(R u110 Z2390 110)⟩,Z3321⟩,⟨⟨(R Z591 u44 44),Z4390,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u86 Z1546 86),(R (R Z5092 u36 36) u87 87),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2622 113),(R (R (R Z6210 u18 18) u82 82) u105 105),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3559⟩,⟨⟨(R u79 Z750 79),(R Z4552 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1905,(R (R Z5462 u87 87) u96 96),Z1905,Z1905⟩,⟨(R u56 (R Z2884 u24 24) 56),(R Z6981 u122 122),(R u56 (R Z2884 u24 24) 56),(R u56 (R Z2884 u24 24) 56)⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z3998 u72 72),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1267,(R (R Z4815 u72 72) u96 96),Z1267,Z1267⟩,⟨(R u108 Z2223 108),(R Z5654 u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3198 u46 46),(R (R (R Z7272 u18 18) u82 82) u105 105),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4150 u36 36),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1423,(R Z4969 u36 36),Z1423,Z1423⟩,⟨(R (R Z2475 u44 44) u46 46),Z5926,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,Z3375⟩,⟨⟨(R u15 Z634 15),(R Z4426 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5117 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2693 84),(R Z6559 u98 98),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3602⟩,⟨⟨(R u79 Z791 79),Z4592,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1937,(R Z5505 u87 87),Z1937,Z1937⟩,⟨Z2972,(R (R (R (R Z7043 u18 18) u74 74) u82 82) u98 98),Z2972,Z2972⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1004 84),Z4692,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2004,(R Z5540 u96 96),Z2004,Z2004⟩,⟨(R u127 Z3049 127),(R (R Z7193 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4044 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,(R (R Z4851 u72 72) u96 96),Z1307,Z1307⟩,⟨(R u108 Z2287 108),(R (R Z5716 u36 36) u96 96),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3249 127),(R Z7645 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4325 u87 87) u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1480,(R Z5003 u96 96),Z1480,Z1480⟩,⟨(R u113 Z2530 113),Z6095,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3455⟩,⟨⟨(R Z695 u46 46),(R Z4476 u36 36),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1812,Z5163,Z1812,Z1812⟩,⟨(R u56 Z2764 56),(R (R Z6752 u18 18) u82 82),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4739 u72 72),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2039,Z5579,Z2039,Z2039⟩,⟨(R Z3097 u44 44),(R (R (R Z7232 u18 18) u82 82) u105 105),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4084 u36 36),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1357,(R Z4881 u72 72),Z1357,Z1357⟩,⟨(R u110 Z2378 110),(R Z5756 u36 36),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u63 Z3270 63),(R Z7717 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4356 u87 87),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1516,Z5027,Z1516,Z1516⟩,⟨(R u49 Z2549 49),(R (R Z6191 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3521⟩,⟨⟨(R u15 Z734 15),(R Z4519 u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1874,(R Z5439 u87 87),Z1874,Z1874⟩,⟨(R u63 Z2826 63),(R (R Z6908 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3955,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1238,(R Z4767 u72 72),Z1238,Z1238⟩,⟨Z2095,(R Z5608 u36 36),Z2095,Z2095⟩,⟨(R u127 Z3153 127),(R (R (R Z7254 u18 18) u82 82) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z354,(R Z4130 u87 87),Z354,Z354⟩,⟨Z1397,Z4920,Z1397,Z1397⟩,⟨(R u110 Z2394 110),(R Z5788 u36 36),(R u110 Z2394 110),(R u110 Z2394 110)⟩,Z3326⟩,⟨⟨(R u108 Z610 108),Z4402,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5098 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),(R (R Z6224 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3572⟩,⟨⟨Z758,(R Z4566 u36 36),Z758,Z758⟩,⟨Z1919,(R (R Z5471 u36 36) u87 87),Z1919,Z1919⟩,⟨(R u49 Z2920 49),(R Z6994 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4006 u72 72) u96 96),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1277,(R Z4820 u72 72),Z1277,Z1277⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5663 u36 36),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R Z3203 u46 46),(R (R (R (R Z7282 u18 18) u82 82) u105 105) u122 122),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u1 Z423 1),Z4166,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1430,Z4977,Z1430,Z1430⟩,⟨(R Z2479 u44 44),(R (R Z5964 u18 18) u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3394⟩,⟨⟨(R u79 Z647 79),Z4434,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5127 u96 96),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u49 Z2706 49),Z6591,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4606,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1948 u46 46),(R Z5511 u36 36),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2983,(R (R (R Z7051 u18 18) u74 74) u82 82),Z2983,Z2983⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4704,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2015,(R Z5545 u36 36),Z2015,Z2015⟩,⟨(R u127 Z3062 127),(R (R Z7215 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4062 u87 87),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1335 u74 74) u82 82),(R (R Z4857 u72 72) u96 96),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨Z2314,(R Z5723 u96 96),Z2314,Z2314⟩,⟨(R u127 Z3254 127),Z7665,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4332 u36 36) u87 87),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1496,(R Z5010 u96 96),Z1496,Z1496⟩,⟨(R u113 Z2534 113),(R (R Z6132 u74 74) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3462⟩,⟨⟨(R u110 Z712 110),Z4494,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1817,Z5192,Z1817,Z1817⟩,⟨(R u86 Z2789 86),(R (R Z6757 u18 18) u82 82),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3895 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4743 u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u56 Z2046 56),Z5586,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u108 Z3117 108),(R (R (R Z7238 u18 18) u82 82) u98 98),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z302 15),Z4088,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1369,(R Z4899 u72 72),Z1369,Z1369⟩,⟨(R u110 Z2382 110),(R Z5764 u36 36),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u63 Z3274 63),(R Z7741 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z568,Z4370,Z568,Z568⟩,⟨(R u86 Z1531 86),Z5035,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u49 Z2595 49),(R (R (R Z6196 u18 18) u82 82) u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3536⟩,⟨⟨(R u15 Z741 15),(R Z4532 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1891,(R Z5450 u87 87),Z1891,Z1891⟩,⟨(R u56 Z2860 56),(R (R Z6915 u18 18) u82 82),(R u56 Z2860 56),(R u56 Z2860 56)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3974 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1248,(R (R (R Z4802 u72 72) u87 87) u96 96),Z1248,Z1248⟩,⟨(R Z2104 u42 42),(R Z5616 u36 36),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3164 127),(R (R (R Z7259 u18 18) u82 82) u105 105),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z366,Z4135,Z366,Z366⟩,⟨Z1404,(R (R Z4955 u87 87) u96 96),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5812,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3341⟩,⟨⟨(R u15 Z619 15),Z4408,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1627 u24 24),Z5103,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2647,(R (R Z6228 u18 18) u82 82),Z2647,Z2647⟩,Z3581⟩,⟨⟨(R u15 Z762 15),(R Z4576 u36 36),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1924,(R Z5477 u87 87),Z1924,Z1924⟩,⟨(R u49 Z2929 49),Z7019,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4014 u72 72),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1286,(R Z4825 u72 72),Z1286,Z1286⟩,⟨(R u108 Z2274 108),(R Z5671 u36 36),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u110 Z3219 110),Z7332,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u65 Z446 65),Z4174,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1443 u96 96),Z4982,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u108 Z2497 108),(R Z6007 u105 105),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3403⟩,⟨⟨(R u79 Z658 79),Z4448,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1737 u42 42),Z5136,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2731 113),Z6622,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4618,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u110 Z1959 110),(R Z5521 u96 96),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R Z2990 u42 42),(R (R Z7176 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,Z4718,Z1038,Z1038⟩,⟨Z2027,(R Z5550 u36 36),Z2027,Z2027⟩,⟨Z3073,(R (R Z7224 u18 18) u82 82),Z3073,Z3073⟩⟩,⟨⟨Z249,Z4072,Z249,Z249⟩,⟨(R (R (R Z1340 u74 74) u82 82) u122 122),(R (R Z4864 u36 36) u72 72),(R (R (R Z1340 u74 74) u82 82) u122 122),(R (R (R Z1340 u74 74) u82 82) u122 122)⟩,⟨(R Z2319 u46 46),(R Z5738 u96 96),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3261 127),(R Z7690 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4340 u87 87),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1501,(R Z5016 u36 36),Z1501,Z1501⟩,⟨(R u113 Z2538 113),(R (R Z6170 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3467⟩,⟨⟨(R u15 Z726 15),Z4506,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u108 Z1853 108),(R (R Z5421 u36 36) u87 87),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2800 u120 120),(R (R (R Z6763 u18 18) u82 82) u122 122),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3672⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z3918,(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨Z1142,(R Z4750 u72 72),Z1142,Z1142⟩,⟨Z2058,Z5596,Z2058,Z2058⟩,⟨(R u63 Z3126 63),(R (R (R Z7242 u18 18) u82 82) u105 105),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4102,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1382,Z4908,Z1382,Z1382⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z5775 u36 36),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨Z3317,Z7801,Z3317,Z3317⟩⟩,⟨⟨Z582,(R Z4379 u96 96),Z582,Z582⟩,⟨(R u86 Z1535 86),Z5056,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2608 49),(R (R Z6204 u18 18) u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3542⟩,⟨⟨(R u79 Z745 79),(R Z4540 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1896,(R (R Z5455 u87 87) u96 96),Z1896,Z1896⟩,⟨(R u56 Z2871 56),Z6960,(R u56 Z2871 56),(R u56 Z2871 56)⟩,Z3722⟩⟩,⟨⟨⟨Z139,(R (R Z3990 u72 72) u87 87),Z139,Z139⟩,⟨Z1261,(R (R Z4809 u72 72) u87 87),Z1261,Z1261⟩,⟨Z2204,Z5643,Z2204,Z2204⟩,⟨Z3177,(R (R Z7265 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R Z377 u24 24),Z4142,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1413,(R Z4964 u87 87),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5853,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3355⟩,⟨⟨(R u15 Z630 15),Z4418,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1631 u24 24),Z5111,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u84 Z2682 84),Z6451,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3593⟩,⟨⟨(R u15 Z766 15),(R Z4586 u36 36),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1930,(R Z5498 u87 87),Z1930,Z1930⟩,⟨(R u113 Z2956 113),(R (R (R Z7038 u18 18) u74 74) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4026 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1291,(R Z4834 u72 72),Z1291,Z1291⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5704,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u63 Z3234 63),Z7368,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z462,Z4186,Z462,Z462⟩,⟨Z1456,Z4990,Z1456,Z1456⟩,⟨(R u49 Z2515 49),(R (R Z6034 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3418⟩,⟨⟨Z671,Z4456,Z671,Z671⟩,⟨(R Z1788 u36 36),(R Z5144 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6667 u105 105),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3633⟩,⟨⟨(R Z940 u20 20),Z4646,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1973 u98 98),Z5530,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u63 Z3023 63),(R (R Z7181 u18 18) u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3848,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4686,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1990,(R Z5536 u96 96),Z1990,Z1990⟩,⟨(R u63 Z3036 63),(R (R Z7190 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4034 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1300,(R Z4845 u72 72),Z1300,Z1300⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z5712 u36 36) u96 96),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3243 63),(R Z7589 u98 98),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4320 u87 87),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1471,Z5000,Z1471,Z1471⟩,⟨(R u113 Z2527 113),Z6071,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3445⟩,⟨⟨Z692,(R Z4470 u96 96),Z692,Z692⟩,⟨Z1808,(R Z5155 u36 36),Z1808,Z1808⟩,⟨(R u56 Z2755 56),(R (R Z6748 u18 18) u82 82),(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1075 u87 87),(R (R Z4736 u72 72) u87 87),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u56 Z2033 56),Z5558,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R Z3094 u44 44),(R (R Z7229 u18 18) u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4079 u96 96),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1351,(R Z4872 u72 72),Z1351,Z1351⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z5749 u96 96),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u63 Z3267 63),(R Z7711 u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4353 u87 87),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,Z5023,Z1510,Z1510⟩,⟨(R u49 Z2544 49),(R (R Z6186 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3506⟩,⟨⟨(R u15 Z731 15),(R (R Z4515 u36 36) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1867 u98 98),(R Z5431 u87 87),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u63 (R u56 Z2815 56) 63),(R (R Z6905 u18 18) u82 82),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3943,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1155,(R (R Z4758 u36 36) u72 72),Z1155,Z1155⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z5604 u96 96),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u63 Z3140 63),(R (R (R Z7249 u18 18) u82 82) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4116,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1393,Z4913,Z1393,Z1393⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z5782 u36 36),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,Z3323⟩,⟨⟨(R u108 Z600 108),Z4392,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1549 u96 96),(R Z5093 u87 87),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2623 113),(R (R (R Z6211 u18 18) u82 82) u105 105),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3560⟩,⟨⟨(R u79 Z751 79),(R Z4554 u36 36),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,(R (R Z5463 u87 87) u96 96),Z1911,Z1911⟩,⟨(R u56 (R Z2885 u24 24) 56),Z6985,(R u56 (R Z2885 u24 24) 56),(R u56 (R Z2885 u24 24) 56)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4000 u72 72),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1268,(R (R Z4816 u36 36) u72 72),Z1268,Z1268⟩,⟨(R u108 Z2224 108),(R Z5659 u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3199,(R (R Z7275 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z411 1),(R Z4152 u36 36),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1424,Z4970,Z1424,Z1424⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z5959 u74 74),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,Z3378⟩,⟨⟨Z643,(R Z4428 u96 96),Z643,Z643⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5118,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2694 u120 120),(R Z6563 u98 98),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3603⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z4600,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1940,(R Z5508 u87 87),Z1940,Z1940⟩,⟨Z2976,(R (R (R Z7044 u18 18) u74 74) u82 82),Z2976,Z2976⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1006 84),Z4694,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2006,(R Z5541 u96 96),Z2006,Z2006⟩,⟨(R u127 Z3051 127),(R (R Z7194 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4046 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1309 u18 18),(R (R Z4853 u72 72) u96 96),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u108 Z2288 108),(R Z5719 u96 96),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u127 Z3250 127),(R Z7650 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z512,(R (R Z4326 u87 87) u96 96),Z512,Z512⟩,⟨Z1491,(R Z5004 u96 96),Z1491,Z1491⟩,⟨(R u113 Z2531 113),(R (R (R Z6102 u18 18) u74 74) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3456⟩,⟨⟨(R Z697 u46 46),Z4478,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1813,Z5164,Z1813,Z1813⟩,⟨(R u56 Z2767 56),(R (R Z6753 u18 18) u82 82),(R u56 Z2767 56),(R u56 Z2767 56)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1111 86),(R (R Z4740 u72 72) u96 96),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u56 Z2040 56),Z5580,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u108 Z3105 108),(R (R Z7235 u18 18) u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u86 Z293 86),Z4085,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1361,(R Z4882 u72 72),Z1361,Z1361⟩,⟨(R u110 (R u106 Z2379 106) 110),(R Z5757 u36 36),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u63 Z3271 63),(R Z7731 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z562,(R Z4362 u87 87),Z562,Z562⟩,⟨Z1519,Z5028,Z1519,Z1519⟩,⟨(R u113 Z2568 113),(R (R Z6192 u18 18) u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3522⟩,⟨⟨(R u15 Z735 15),(R Z4520 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1879,(R Z5441 u87 87),Z1879,Z1879⟩,⟨(R u127 Z2846 127),(R (R Z6909 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3959,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1239,(R (R Z4799 u72 72) u87 87),Z1239,Z1239⟩,⟨Z2096,(R Z5611 u36 36),Z2096,Z2096⟩,⟨(R u127 Z3154 127),(R (R (R Z7255 u18 18) u82 82) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z357,(R Z4132 u87 87),Z357,Z357⟩,⟨Z1398,(R Z4952 u87 87),Z1398,Z1398⟩,⟨(R u110 Z2398 110),Z5792,(R u110 Z2398 110),(R u110 Z2398 110)⟩,Z3327⟩,⟨⟨(R u108 Z611 108),Z4404,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5100 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z6225 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3575⟩,⟨⟨(R u15 Z759 15),(R Z4568 u36 36),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1920,(R (R Z5472 u36 36) u87 87),Z1920,Z1920⟩,⟨(R u49 Z2921 49),(R Z6999 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4008 u72 72) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1282,(R Z4821 u72 72),Z1282,Z1282⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5667 u36 36),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u110 Z3211 110),(R (R Z7290 u18 18) u82 82),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u1 Z424 1),Z4168,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u84 Z1434 84),Z4979,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u110 (R u108 Z2491 108) 110),(R Z5991 u98 98),(R u110 (R u108 Z2491 108) 110),(R u110 (R u108 Z2491 108) 110)⟩,Z3395⟩,⟨⟨(R u79 Z648 79),Z4436,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5128 u36 36),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u49 Z2707 49),Z6595,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4607,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1950 u46 46),Z5517,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2986 u42 42),(R (R (R (R Z7052 u18 18) u74 74) u82 82) u122 122),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4706,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2016,(R Z5546 u36 36),Z2016,Z2016⟩,⟨(R u127 Z3063 127),(R (R Z7216 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4064 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1336 u82 82) u122 122),(R (R Z4858 u72 72) u96 96),(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,⟨Z2315,(R Z5724 u96 96),Z2315,Z2315⟩,⟨(R u127 Z3256 127),Z7671,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4333 u87 87),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1497,(R Z5011 u96 96),Z1497,Z1497⟩,⟨(R u113 Z2535 113),(R Z6144 u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3463⟩,⟨⟨(R u110 Z713 110),Z4496,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u108 Z1849 108),(R Z5418 u87 87),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u86 Z2797 86),(R (R (R Z6758 u18 18) u82 82) u105 105),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3902,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1122 86),(R Z4746 u72 72),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u56 Z2050 56),(R Z5587 u96 96),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z3119 u122 122),(R (R Z7239 u18 18) u82 82),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u15 Z305 15),Z4092,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1370,(R Z4900 u72 72),Z1370,Z1370⟩,⟨(R u110 Z2383 110),(R Z5766 u36 36),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u127 Z3291 127),(R Z7746 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z573,Z4374,Z573,Z573⟩,⟨Z1532,Z5043,Z1532,Z1532⟩,⟨(R u49 Z2597 49),(R (R Z6198 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3538⟩,⟨⟨(R u79 Z742 79),(R Z4534 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1892,(R Z5452 u87 87),Z1892,Z1892⟩,⟨(R u56 Z2862 56),(R (R (R Z6916 u18 18) u82 82) u122 122),(R u56 Z2862 56),(R u56 Z2862 56)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3976 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,(R (R (R Z4803 u36 36) u72 72) u87 87),Z1254,Z1254⟩,⟨(R Z2107 u42 42),Z5621,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3165 127),(R (R Z7262 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4136,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1406,(R (R Z4956 u36 36) u87 87),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5813,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3351⟩,⟨⟨(R u15 Z620 15),Z4413,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1628 u24 24),(R Z5104 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u56 Z2652 56),(R (R (R Z6230 u18 18) u82 82) u122 122),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3587⟩,⟨⟨(R u15 Z763 15),(R Z4582 u36 36),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1925,(R Z5479 u87 87),Z1925,Z1925⟩,⟨(R u49 Z2930 49),Z7020,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3765⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4017 u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1287,(R (R Z4827 u72 72) u96 96),Z1287,Z1287⟩,⟨(R u108 Z2276 108),Z5676,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u110 Z3223 110),Z7344,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u65 Z449 65),Z4176,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,Z4983,Z1447,Z1447⟩,⟨(R u108 Z2498 108),Z6019,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3412⟩,⟨⟨(R u79 Z659 79),Z4450,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1765,Z5137,Z1765,Z1765⟩,⟨(R u113 Z2732 113),(R Z6632 u105 105),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3619⟩,⟨⟨Z917,Z4630,Z917,Z917⟩,⟨(R u110 Z1964 110),(R Z5522 u36 36),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R Z2991 u42 42),(R (R Z7177 u18 18) u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1039,Z4720,Z1039,Z1039⟩,⟨Z2028,Z5553,Z2028,Z2028⟩,⟨Z3080,(R (R Z7225 u18 18) u82 82),Z3080,Z3080⟩⟩,⟨⟨Z251,Z4074,Z251,Z251⟩,⟨Z1341,(R (R Z4866 u36 36) u72 72),Z1341,Z1341⟩,⟨(R u110 Z2329 110),(R Z5739 u96 96),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3263 127),(R Z7695 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4346 u87 87),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1503,(R Z5017 u36 36),Z1503,Z1503⟩,⟨(R u113 Z2540 113),(R (R Z6172 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3498⟩,⟨⟨(R u15 Z727 15),Z4508,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 Z1861 108),(R Z5422 u87 87),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2806,Z6807,Z2806,Z2806⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3922,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R (R Z4753 u72 72) u87 87),Z1148,Z1148⟩,⟨Z2061,(R (R Z5598 u36 36) u96 96),Z2061,Z2061⟩,⟨(R u63 Z3127 63),(R (R Z7245 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4104,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1388,Z4909,Z1388,Z1388⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z5777 u36 36),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,Z3318⟩,⟨⟨(R Z588 u44 44),(R Z4380 u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1536,(R Z5088 u87 87),Z1536,Z1536⟩,⟨(R u49 Z2609 49),(R (R Z6206 u18 18) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3543⟩,⟨⟨(R u79 Z747 79),(R Z4546 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,(R (R Z5458 u87 87) u96 96),Z1897,Z1897⟩,⟨(R u56 (R Z2881 u24 24) 56),(R Z6972 u98 98),(R u56 (R Z2881 u24 24) 56),(R u56 (R Z2881 u24 24) 56)⟩,Z3724⟩⟩,⟨⟨⟨Z141,(R (R Z3992 u72 72) u87 87),Z141,Z141⟩,⟨Z1262,(R (R Z4811 u72 72) u87 87),Z1262,Z1262⟩,⟨Z2205,Z5648,Z2205,Z2205⟩,⟨Z3182,(R (R Z7269 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R Z378 u24 24),Z4144,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1416 u20 20),(R Z4965 u87 87),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5858,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3357⟩,⟨⟨(R u15 Z631 15),Z4419,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1659,Z5113,Z1659,Z1659⟩,⟨(R u84 Z2683 84),(R Z6531 u122 122),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3594⟩,⟨⟨(R u15 Z767 15),(R Z4587 u36 36),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1931,(R Z5499 u87 87),Z1931,Z1931⟩,⟨(R (R Z2961 u105 105) u122 122),(R (R (R Z7040 u18 18) u74 74) u82 82),(R (R Z2961 u105 105) u122 122),(R (R Z2961 u105 105) u122 122)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4028 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1292,(R Z4836 u72 72),Z1292,Z1292⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5707,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3235 63),Z7423,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z465,Z4188,Z465,Z465⟩,⟨Z1464,(R Z4991 u96 96),Z1464,Z1464⟩,⟨(R u49 Z2518 49),(R (R Z6035 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3420⟩,⟨⟨Z676,Z4462,Z676,Z676⟩,⟨(R Z1789 u36 36),(R Z5146 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2744 113),Z6703,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3635⟩,⟨⟨(R Z941 u20 20),Z4674,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1977,Z5531,Z1977,Z1977⟩,⟨(R u63 Z3024 63),(R (R Z7185 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26390 ok26390)
