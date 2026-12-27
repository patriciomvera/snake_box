import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s31088 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 10847144912192639614982) (lf 13422690368) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7583948817) (lf 1098989372571549770) (lf 7583948817) (lf 7583948817)) (node (lf 16577781975) (lf 8707836061681529323540) (lf 16577781975) (lf 16577781975))) (node (node (lf 5033517067) (lf 138546787123216) (lf 5033517067) (lf 5033517067)) (node (lf 31339638579221) (lf 9150566962934502342742) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733373595) (lf 1044925280483049480) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245789) (lf 9003001990056021557284) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429659287) (lf 109961364242456) (lf 14429659287) (lf 14429659287)) (node (lf 138001260109995) (lf 1062926485121916940) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 6272631652368769122316) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 8707908135768241799218) (lf 3293449) (lf 3293449))) (node (node (lf 103914386137229) (lf 12214255668) (lf 103914386137229) (lf 103914386137229)) (node (lf 127007486173319) (lf 1098983323848310826) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040943819) (lf 8560262104693537964044) (lf 16040943819) (lf 16040943819)) (node (lf 3162439) (lf 8117540277710028996676) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 917571) (lf 1335435) (lf 1335435)) (node (lf 10994736874783047434250) (lf 1117015860944044096) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 981902380672499858) (lf 1044956072647655516) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643749955257345633878072) (lf 8560054952304818077732) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537246859) (lf 1008923970718318608) (lf 10537246859) (lf 10537246859)) (node (lf 64325524299797) (lf 105013292728328) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725987057693) (lf 882806686598234120) (lf 68725987057693) (lf 68725987057693)) (node (lf 9335178535360133824700) (lf 9002857875967457067046) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 119307280507029) (lf 1116976278525575192) (lf 119307280507029) (lf 119307280507029)) (node (lf 68723839311901) (lf 1044916484390510612) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241477) (lf 7748380185467472363532) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 8707755016679445807160) (lf 3522847) (lf 3522847))) (node (node (lf 778263) (lf 138546787123252) (lf 778263) (lf 778263)) (node (lf 1663051) (lf 1044940129259290680) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 8117306064141126238228) (lf 16040943823) (lf 16040943823)) (node (lf 3277145) (lf 8560235117180634153034) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221601413) (lf 1008892084880637968) (lf 13221601413) (lf 13221601413)) (node (lf 1941669) (lf 117661166862422) (lf 1941669) (lf 1941669)) (node (lf 1777753) (lf 846753699786227720) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812229816) (lf 9002839860469435924516) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12013707411) (lf 702645112269930520) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 127556167467016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843423) (lf 990899676335603720) (lf 1843423) (lf 1843423)) (node (lf 2056383) (lf 9002893906963499352106) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 837755300114546716) (lf 6107389979) (lf 6107389979)) (node (lf 11806208975238779568160) (lf 909817291058266148) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040927463) (lf 7453313345080875483148) (lf 16040927463) (lf 16040927463)) (node (lf 3457327) (lf 9003074058645175894072) (lf 3457327) (lf 3457327))) (node (node (lf 2214830097) (lf 123152819290164) (lf 2214830097) (lf 2214830097)) (node (lf 6241738821) (lf 891820484734795844) (lf 6241738821) (lf 6241738821)) (node (lf 16846315731) (lf 7231925398996240449556) (lf 16846315731) (lf 16846315731)) (node (lf 3178857) (lf 8707908156658962727000) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13355901063) (lf 12214255632) (lf 13355901063) (lf 13355901063)) (node (lf 32439284424723) (lf 1135020364117442638) (lf 32439284424723) (lf 32439284424723)) (node (lf 123709622395033) (lf 882786895388639240) (lf 123709622395033) (lf 123709622395033)) (node (lf 16846315707) (lf 8117459195324550135844) (lf 16846315707) (lf 16846315707))) (node (node (lf 86321931657363) (lf 8264961083723387158552) (lf 86321931657363) (lf 86321931657363)) (node (lf 11511308769138242404376) (lf 846753702135431180) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 942181) (lf 1099008059235991560) (lf 942181) (lf 942181)) (node (lf 17249050849) (lf 8707709977384637136946) (lf 17249050849) (lf 17249050849))) (node (node (lf 51129237020685) (lf 10469900316) (lf 51129237020685) (lf 51129237020685)) (node (lf 125357748953282) (lf 860290894061338662) (lf 125357748953282) (lf 125357748953282)) (node (lf 16712016103) (lf 8117450174931155845132) (lf 16712016103) (lf 16712016103)) (node (lf 3440955) (lf 8707809062073997606972) (lf 3440955) (lf 3440955))) (node (node (lf 417827) (lf 136351656640566) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 945864786217418822) (lf 1695823) (lf 1695823)) (node (lf 1135043461982863588) (lf 7969840197942238478356) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3424633)))) (node (node (node (node (lf 90119) (lf 83570400452632) (lf 90119) (lf 90119)) (node (lf 1368229) (lf 113257214492736) (lf 1368229) (lf 1368229)) (node (lf 7584096273) (lf 1044950575089516626) (lf 7584096273) (lf 7584096273)) (node (lf 2039929) (lf 9003056024455457079316) (lf 2039929) (lf 2039929))) (node (node (lf 13624254603) (lf 123158724870160) (lf 13624254603) (lf 13624254603)) (node (lf 64325524299827) (lf 9150593986731289870426) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029675162) (lf 882798990016725000) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719085) (lf 9002776811174164250662) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642887) (lf 9298086838244058185752) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 860278798225293332) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 7231862344203410636812) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 7969840217733447778360) (lf 3178773) (lf 3178773))) (node (node (lf 6936696433977169445004) (lf 1135007169977434164) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466154191170060422) (lf 891817741525762098) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772246187) (lf 8707854071681992327180) (lf 15772246187) (lf 15772246187)) (node (lf 3342663) (lf 8560280149878373056580) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 819738698689216528) (lf 872488965) (lf 872488965)) (node (lf 15771984011) (lf 13826064462) (lf 15771984011) (lf 15771984011)) (node (lf 48934106587207) (lf 1098999268176199772) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775456473) (lf 7969795170742057713700) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5301985295) (lf 1008926169741606928) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 105014500835336) (lf 1499191) (lf 1499191)) (node (lf 139103053766813) (lf 990893079265738760) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 7969885243834116915238) (lf 1056863) (lf 1056863))) (node (node (lf 119309428007061) (lf 85766202359836) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685107357) (lf 1098959680724262932) (lf 12685107357) (lf 12685107357)) (node (lf 15906676901) (lf 9002776796880513089548) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 8707773031077955321912) (lf 3260709) (lf 3260709))) (node (node (lf 1319063) (lf 13825065012) (lf 1319063) (lf 1319063)) (node (lf 129207314800843) (lf 882810542942093372) (lf 129207314800843) (lf 129207314800843)) (node (lf 70926084186217) (lf 6272640663966070390804) (lf 70926084186217) (lf 70926084186217)) (node (lf 3490139) (lf 8707836091368343273546) (lf 3490139) (lf 3490139)))) (node (node (node (lf 882795696851353733) (lf 123151745138704) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12684927117) (lf 123158725001312) (lf 12684927117) (lf 12684927117)) (node (lf 66526963769369) (lf 945832893064773640) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056315) (lf 7969840206738331500580) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 83567179104280) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 134153237331976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 1044946171204288520) (lf 1843297) (lf 1843297)) (node (lf 1958079) (lf 9003074050948594499626) (lf 1958079) (lf 1958079))) (node (node (lf 14698127515) (lf 1008892084880932892) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 990896932388569124) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 8560117989505461846028) (lf 16040911047) (lf 16040911047)) (node (lf 3195187) (lf 8560172059089269456956) (lf 3195187) (lf 3195187))) (node (node (lf 4362346521) (lf 927841584031465526) (lf 4362346521) (lf 4362346521)) (node (lf 6241738765) (lf 945863680263340100) (lf 6241738765) (lf 6241738765)) (node (lf 2007157) (lf 8707664924895688933396) (lf 2007157) (lf 2007157)) (node (lf 3309929) (lf 9003056064037875679324) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9739988966106397196292) (lf 12482723856) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 92487031319405306755432466) (lf 136353804124246) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1008925627905540248) (lf 1062930883167813640) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9298289549712696230074) (lf 8117477209723059650596) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85772108734610) (lf 102264782405656) (lf 85772108734610) (lf 85772108734610)) (node (lf 16711622809) (lf 891789698409218060) (lf 16711622809) (lf 16711622809)) (node (lf 942115) (lf 6567707499954620760076) (lf 942115) (lf 942115)) (node (lf 3187075) (lf 9002893911361545863218) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280076) (lf 9298167905236374257692) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125357547602052) (lf 990896932522786854) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638241481) (lf 8117459182130410602508) (lf 15638241481) (lf 15638241481)) (node (lf 3350935) (lf 9002983988851651575868) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 9298276005921082507318) (lf 1466531) (lf 1466531)) (node (lf 131405532717199) (lf 1044943972181205062) (lf 131405532717199) (lf 131405532717199)) (node (lf 138554908754148) (lf 9002857866071852417044) (lf 138554908754148) (lf 138554908754148)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 7516741684) (lf 1106053) (lf 1106053)) (node (lf 1515685) (lf 15033172032) (lf 1515685) (lf 1515685)) (node (lf 12470404365078690807826) (lf 1098993770618060882) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077785) (lf 7231871364596804927524) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13624369291) (lf 1117005965339246608) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286629) (lf 1135030259722092640) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510321755) (lf 846774590507466760) (lf 6510321755) (lf 6510321755)) (node (lf 139104664527069) (lf 8707664934791293583398) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 13745439023113) (lf 136349643374616) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738222026805) (lf 882810540257738772) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852630117) (lf 7969732107153134878732) (lf 7852630117) (lf 7852630117)) (node (lf 3326229) (lf 9002857885863061717048) (lf 3326229) (lf 3326229))) (node (node (lf 8117414155484147122316) (lf 1008908577555300404) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128107668906183) (lf 1044940128856637490) (lf 128107668906183) (lf 128107668906183)) (node (lf 8389533805) (lf 9003074034455920082956) (lf 8389533805) (lf 8389533805)) (node (lf 3277139) (lf 9003074065242245660740) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1409392645) (lf 10200743952) (lf 1409392645) (lf 1409392645)) (node (lf 1400973) (lf 113263120351310) (lf 1400973) (lf 1400973)) (node (lf 119311441748119) (lf 1099005865245966440) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956283577) (lf 9002812838871671652388) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1140957193) (lf 1135030259721961488) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855654) (lf 107758515421192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1135030266232520860) (lf 891816085010481160) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138689183988937637950) (lf 9003001991155533185062) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 7969822190145161576596) (lf 1008892084880834588) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138551150198940) (lf 860288694903832612) (lf 138551150198940) (lf 138551150198940)) (node (lf 9003074085041038983332) (lf 7969795157547918180364) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211559) (lf 8117540271112959230008) (lf 3211559) (lf 3211559))) (node (node (lf 1269903) (lf 14362001460) (lf 1269903) (lf 1269903)) (node (lf 981897982089117834) (lf 972882535489667132) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679219) (lf 7305658332095684329492) (lf 7852679219) (lf 7852679219)) (node (lf 3440993) (lf 9003056054142271029322) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2617319431) (lf 13422198800) (lf 2617319431) (lf 2617319431)) (node (lf 25841409253391) (lf 123159127523406) (lf 25841409253391) (lf 25841409253391)) (node (lf 1549304248956297240) (lf 1062926485121237000) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 8389615675) (lf 9002857874867945439268) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 1008889885857579032) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 860277698176778252) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709890961569) (lf 1062964968028782600) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658067569) (lf 8117396152626348228658) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111115) (lf 13423050780) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 1062939679261188132) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 7453331359479384997900) (lf 15503777959) (lf 15503777959)) (node (lf 3424565) (lf 8560181066288524214332) (lf 3424565) (lf 3424565))) (node (node (lf 6510092321) (lf 1116992771199598646) (lf 6510092321) (lf 6510092321)) (node (lf 565261) (lf 1044942878508122180) (lf 565261) (lf 565261)) (node (lf 13724936103172250681444) (lf 7969822183543728963604) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3482023))) (node (node (node (lf 1188963496839159814) (lf 1116994970222805008) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 133603213598867) (lf 138553095848026) (lf 133603213598867) (lf 133603213598867)) (node (lf 1117015867454455960) (lf 801730896981164040) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 68727329366077) (lf 8560235096289913225252) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237015) (lf 10201071640) (lf 1237015) (lf 1237015)) (node (lf 67624059232307) (lf 945832893937762316) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990885) (lf 7453151215494289850380) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 8560199075189475590194) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230805) (lf 4295393326) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736546106338197510) (lf 1098983323579875366) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742795) (lf 7969903243938975268876) (lf 7315742795) (lf 7315742795)) (node (lf 3506497) (lf 8707908141265799938108) (lf 3506497) (lf 3506497))) (node (node (lf 1315106069256880132) (lf 102262098100282) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1071978770998050958) (lf 1098987168514957382) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147447) (lf 7453376399873705295892) (lf 8121147447) (lf 8121147447)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 15033720928) (lf 1138823) (lf 1138823)) (node (lf 127555698213028) (lf 117655261069376) (lf 127555698213028) (lf 127555698213028)) (node (lf 133605361377491) (lf 1062968272133914712) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445950943288) (lf 8560036937906308562980) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15944059559947) (lf 917520) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325255864357) (lf 127556167467103) (lf 64325255864357) (lf 64325255864357)) (node (lf 6241869853) (lf 1044932977064558600) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345131228) (lf 9002839861568947552294) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 48932092846089) (lf 9298140881439586730008) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723570860085) (lf 945860935041040404) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564517) (lf 9002749775282748817420) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 8560172056890246201400) (lf 3391773) (lf 3391773))) (node (node (lf 778273) (lf 524340) (lf 778273) (lf 778273)) (node (lf 127556839325892) (lf 860290895269298232) (lf 127556839325892) (lf 127556839325892)) (node (lf 138554371817700) (lf 6936714443421567451156) (lf 138554371817700) (lf 138554371817700)) (node (lf 3424599) (lf 9003002008747719229510) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630683653) (lf 85765396856848) (lf 4630683653) (lf 4630683653)) (node (lf 15906349227) (lf 1638512) (lf 15906349227) (lf 15906349227)) (node (lf 8191327264458147414166) (lf 666609712007053320) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956185305) (lf 7969822192339821985828) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3422740499) (lf 702645109048705048) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957911) (lf 115461539381256) (lf 101717107957911) (lf 101717107957911)) (node (lf 794719) (lf 990895278289027080) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 7969822195638356869162) (lf 2105567) (lf 2105567))) (node (node (lf 1269787) (lf 837755296893321244) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 882795693293994020) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 9002812825677532119052) (lf 7047274567) (lf 7047274567)) (node (lf 3244331) (lf 8707854095871248138296) (lf 3244331) (lf 3244331))) (node (node (lf 1564823) (lf 16643981364) (lf 1564823) (lf 1564823)) (node (lf 614469) (lf 1062954528037240892) (lf 614469) (lf 614469)) (node (lf 16846332147) (lf 7969759133148945661972) (lf 16846332147) (lf 16846332147)) (node (lf 3195235) (lf 9003074072938827055186) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4765048839) (lf 123151745187856) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 8265105228598277226574) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 136903762043081) (lf 765693303332175880) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980599019) (lf 8560172045895129923620) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182836931263069331474) (lf 819738699360550936) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 35737953542169) (lf 860285394758287372) (lf 35737953542169) (lf 35737953542169)) (node (lf 9445746397716005191840) (lf 1062970465587003400) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658034753) (lf 7231970451485188653106) (lf 8658034753) (lf 8658034753))) (node (node (lf 33537051025421) (lf 927827292662120476) (lf 33537051025421) (lf 33537051025421)) (node (lf 1728707) (lf 1098968476817285156) (lf 1728707) (lf 1728707)) (node (lf 1621361843598311524) (lf 8707709956493916209164) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3522871) (lf 8707773033276978577468) (lf 3522871) (lf 3522871))) (node (node (lf 123156108116120) (lf 9150512902146787754038) (lf 123156108116120) (lf 123156108116120)) (node (lf 7315628101) (lf 1098986074036666436) (lf 7315628101) (lf 7315628101)) (node (lf 13724936101522781798452) (lf 9002839851673342902292) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3309941))) (node (node (node (lf 5033271307) (lf 117653516058640) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376418857106) (lf 16643981424) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510733439179) (lf 909817289648668680) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 8707836070477622345764) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838921751) (lf 1134990677303099416) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 990868890211549196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 8559955859918876213260) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 9002983983354093436978) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638229) (lf 917550) (lf 103914654638229) (lf 103914654638229)) (node (lf 113812943986823) (lf 909832139498405930) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040960235) (lf 8560235083095773691916) (lf 16040960235) (lf 16040960235)) (node (lf 3195205) (lf 8117477227315245695044) (lf 3195205) (lf 3195205))) (node (node (lf 1876133) (lf 12483166266) (lf 1876133) (lf 1876133)) (node (lf 925775) (lf 1044946177043005514) (lf 925775) (lf 925775)) (node (lf 16712130775) (lf 8707773011286746021908) (lf 16712130775) (lf 16712130775)) (lf 3359103))))) (node (node (node (node (node (lf 90117) (lf 1335312) (lf 90117) (lf 90117)) (node (lf 12282290311) (lf 136352864600128) (lf 12282290311) (lf 12282290311)) (node (lf 925793) (lf 1098989367538212938) (lf 925793) (lf 925793)) (node (lf 16577781943) (lf 9002983966861419020308) (lf 16577781943) (lf 16577781943))) (node (node (lf 9597722763) (lf 113263120072720) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864371) (lf 1008923971792142422) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003407855819) (lf 1062939679260966920) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245757) (lf 8707908128071660404772) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159251) (lf 1117002668952191000) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109979) (lf 1098983321835044876) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990819) (lf 6567779557548658819084) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 9003056040948131495986) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 1008906378532012084) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489772093634) (lf 860288695843356722) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943787) (lf 8707836057283482812428) (lf 16040943787) (lf 16040943787)) (node (lf 3211591) (lf 8560262135479863541828) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 1597552) (lf 1335443) (lf 1335443)) (node (lf 10994736881380117200906) (lf 1135030259721961536) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1089988771729391762) (lf 1044956066809110620) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554793) (lf 6789203550022498926628) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537246853) (lf 117655261069328) (lf 10537246853) (lf 10537246853)) (node (lf 64324987297813) (lf 81370235961352) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369885) (lf 909828284765110280) (lf 8389369885) (lf 8389369885)) (node (lf 9445872510601273245884) (lf 7969876236634862157862) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 119309428007063) (lf 1134990677303492632) (lf 119309428007063) (lf 119309428007063)) (node (lf 68723570810909) (lf 1062954525352886292) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638241445) (lf 8560036924712169029644) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 9002902921859335503928) (lf 3178789) (lf 3178789))) (node (node (lf 516111) (lf 1638452) (lf 516111) (lf 516111)) (node (lf 6107553867) (lf 1062954527768805432) (lf 6107553867) (lf 6107553867)) (node (lf 16040911055) (lf 8560027921910960783380) (lf 16040911055) (lf 16040911055)) (node (lf 3293529) (lf 8707809069770579001418) (lf 3293529) (lf 3293529)))) (node (node (node (lf 11074183301) (lf 85769423388688) (lf 11074183301) (lf 11074183301)) (node (lf 1548429) (lf 1117010368754810966) (lf 1548429) (lf 1548429)) (node (lf 66526963769431) (lf 882782497342062600) (lf 66526963769431) (lf 66526963769431)) (node (lf 9187586568371679461560) (lf 7231970443788607258660) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14161191059) (lf 9297861658262689251352) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 127550328922120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827035) (lf 1062957271447273480) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 8117477213021594533930) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 9297996768450533867548) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601592) (lf 945860936114782244) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577798375) (lf 7748461250260765179916) (lf 16577798375) (lf 16577798375)) (node (lf 3506479) (lf 7453367414664683094076) (lf 3506479) (lf 3506479))) (node (node (lf 4362346525) (lf 1135030259721961524) (lf 4362346525) (lf 4362346525)) (node (lf 7315480645) (lf 909834889686761540) (lf 7315480645) (lf 7315480645)) (node (lf 16846315699) (lf 7969795161945964691476) (lf 16846315699) (lf 16846315699)) (node (lf 3211625) (lf 9003056061838852423768) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13356032135) (lf 1008906378532012048) (lf 13356032135) (lf 13356032135)) (node (lf 63225878470707) (lf 119861129461846) (lf 63225878470707) (lf 63225878470707)) (node (lf 136904298930329) (lf 909808493555515400) (lf 136904298930329) (lf 136904298930329)) (node (lf 16846250203) (lf 8560181053094384680996) (lf 16846250203) (lf 16846250203))) (node (node (lf 86321931657349) (lf 819738702581776408) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416639129) (lf 882810539720867852) (lf 12416639129) (lf 12416639129)) (node (lf 876647) (lf 6051198665889813790732) (lf 876647) (lf 876647)) (node (lf 17249018081) (lf 9002857882564526833714) (lf 17249018081) (lf 17249018081))) (node (node (lf 85835946946058649289785356) (lf 136349911810076) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 109964384813188) (lf 882810541465698342) (lf 109964384813188) (lf 109964384813188)) (node (lf 15638257865) (lf 8560172032700990390284) (lf 15638257865) (lf 15638257865)) (node (lf 3522875) (lf 8117540273311982485564) (lf 3522875) (lf 3522875))) (node (node (lf 1351843) (lf 8265123229802647207990) (lf 1351843) (lf 1351843)) (node (lf 5302214727) (lf 945864779774967878) (lf 5302214727) (lf 5302214727)) (node (lf 1135043461982863588) (lf 8117414150532183326740) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3449251)))) (node (node (node (node (lf 155655) (lf 100060054863924) (lf 155655) (lf 155655)) (node (lf 15637733541) (lf 1117005965339246656) (lf 15637733541) (lf 15637733541)) (node (lf 1513271053890732048) (lf 1044950569250971730) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 66528440393833) (lf 9003074038853966594068) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11476787339) (lf 13422690320) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 9298167939321234718810) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029609626) (lf 945849385739436040) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719069) (lf 6936777503711955402790) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429905047) (lf 117657945423896) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 860280997248581652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852597349) (lf 7305649320498383061004) (lf 7852597349) (lf 7852597349)) (node (lf 3195157) (lf 8117414170323392626744) (lf 3195157) (lf 3195157))) (node (node (lf 8117288054694580748428) (lf 102258876825652) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486466157489704943750) (lf 909832140035276850) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 9003001976861882023948) (lf 1941613) (lf 1941613)) (node (lf 3293521) (lf 8707854102468317904964) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1409359877) (lf 83567178874896) (lf 1409359877) (lf 1409359877)) (node (lf 1053944578863022218) (lf 963883583377424462) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 103367511432038939215052822) (lf 1098999263142862940) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775325369) (lf 8117369123332002562084) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13892706443) (lf 119854284357648) (lf 13892706443) (lf 13892706443)) (node (lf 31339772796967) (lf 105014769303560) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218653) (lf 1062950674377408520) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007735) (lf 9002902911963730853926) (lf 1007735) (lf 1007735))) (node (node (lf 119309428072601) (lf 109961632186396) (lf 119309428072601) (lf 119309428072601)) (node (lf 16980091067) (lf 860278799299035172) (lf 16980091067) (lf 16980091067)) (node (lf 16443547845) (lf 6789203536828359393292) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 9002920936257845018680) (lf 3309861) (lf 3309861))) (node (node (lf 1319055) (lf 1008919572671742004) (lf 1319055) (lf 1319055)) (node (lf 120410416439435) (lf 882808887433527356) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584194665) (lf 6567788569145960087572) (lf 7584194665) (lf 7584194665)) (node (lf 3318163) (lf 8560280153176907939914) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 100059182432272) (lf 1105927) (lf 1105927)) (node (lf 15906152589) (lf 1117015866312949856) (lf 15906152589) (lf 15906152589)) (node (lf 1549304248956297302) (lf 972854491231649800) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8389615731) (lf 8117414159328276348964) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161240211) (lf 109961363750936) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 134148203995144) (lf 1515577) (lf 1515577)) (node (lf 6510321753) (lf 1062960569982205960) (lf 6510321753) (lf 6510321753)) (node (lf 9445859000902036996286) (lf 6936804531906789441586) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627475) (lf 85769423683612) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 990882084351082532) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 8707691942095406694412) (lf 16040911015) (lf 16040911015)) (node (lf 3227955) (lf 8707746011679214305340) (lf 3227955) (lf 3227955))) (node (node (lf 6509830169) (lf 12214337590) (lf 6509830169) (lf 6509830169)) (node (lf 7315480589) (lf 972885278027612228) (lf 7315480589) (lf 7315480589)) (node (lf 68727597867123) (lf 9002812830075578630164) (lf 68727597867123) (lf 68727597867123)) (node (lf 3342697) (lf 9003074078436385194076) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9739988966106397196292) (lf 963872580610506768) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102816619585683) (lf 138552827412566) (lf 102816619585683) (lf 102816619585683)) (node (lf 1117015867454570648) (lf 1098959680723648520) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2072701) (lf 8560199067492894195748) (lf 2072701) (lf 2072701))) (node (node (lf 83572884127876) (lf 9297996766251510611992) (lf 83572884127876) (lf 83572884127876)) (node (lf 136351858475160) (lf 909832137485139980) (lf 136351858475160) (lf 136351858475160)) (node (lf 106994141370981130044981282) (lf 6789068428839538032652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 8117459203021131530290) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736230924) (lf 9298275991627431346204) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 1044940128051331110) (lf 1630279) (lf 1630279)) (node (lf 16712016073) (lf 8560181039900245147660) (lf 16712016073) (lf 16712016073)) (node (lf 3375425) (lf 8560280145480326545468) (lf 3375425) (lf 3375425))) (node (node (lf 1351717) (lf 109963645550650) (lf 1351717) (lf 1351717)) (node (lf 131405532684431) (lf 1062958376529264710) (lf 131405532684431) (lf 131405532684431)) (node (lf 138555110105316) (lf 8560172037099036901396) (lf 138555110105316) (lf 138555110105316)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 138546787147828) (lf 1138821) (lf 1138821)) (node (lf 1908901) (lf 917568) (lf 1908901) (lf 1908901)) (node (lf 12470512451469747699730) (lf 1098993765584724050) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528306077753) (lf 7305658340891777351716) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13624500363) (lf 14362001424) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286613) (lf 105012756471820) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725987057755) (lf 882803388063301640) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527037) (lf 9002812839971183280166) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 31337759285257) (lf 138548666662936) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026781) (lf 882786897200971796) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 8117306059743079727116) (lf 7315693637) (lf 7315693637)) (node (lf 3375385) (lf 7453367412465659838520) (lf 3375385) (lf 3375385))) (node (node (lf 8117414157133615890572) (lf 102262098051124) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 128107668906181) (lf 1062954527366152242) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429788193594314408036) (lf 6125057704176870785044) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293523) (lf 9002920943954426413126) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2483134469) (lf 1008889885857349648) (lf 2483134469) (lf 2483134469)) (node (lf 1941675) (lf 14362935382) (lf 1941675) (lf 1941675)) (node (lf 135804250415303) (lf 1099005860212703327) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238745) (lf 6936804524210208047140) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1204243) (lf 136347495825424) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 108864469516296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553297944732) (lf 909830483788398600) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105595) (lf 9003056034351061729318) (lf 2105595) (lf 2105595))) (node (node (lf 972878684850667668) (lf 85769423585308) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564735) (lf 860290893927120932) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 8117369110137863028748) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 8560262128882793775160) (lf 3309863) (lf 3309863))) (node (node (lf 1564827) (lf 14630469684) (lf 1564827) (lf 1564827)) (node (lf 1053955576127045770) (lf 990895278490615868) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986896947) (lf 7969741118750436147220) (lf 7986896947) (lf 7986896947)) (node (lf 3490145) (lf 9003074068540780544074) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4764803079) (lf 113254932578320) (lf 4764803079) (lf 4764803079)) (node (lf 61026049810471) (lf 13825343566) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709622509769) (lf 1098955282677071880) (lf 123709622509769) (lf 123709622509769)) (node (lf 8255332411) (lf 7453367401470543560740) (lf 8255332411) (lf 8255332411))) (node (node (lf 29139004497941) (lf 83570400329752) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558553) (lf 738667311078342668) (lf 35737953558553) (lf 35737953558553)) (node (lf 141302345474209) (lf 990910671452045320) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658067521) (lf 8560118010396182773810) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698373275) (lf 1008916278163537948) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 1062954526426628132) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 7969840193544191967244) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359031) (lf 8707755018878469062716) (lf 3359031) (lf 3359031))) (node (node (lf 10805813401) (lf 1135007169977516086) (lf 10805813401) (lf 10805813401)) (node (lf 893021) (lf 1044942872669577284) (lf 893021) (lf 893021)) (node (lf 112434676557187077582389300) (lf 8117396136133673811988) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3178869))) (node (node (node (lf 1188963496839159812) (lf 13422297104) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 837769598262853778) (lf 15033303136) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 828752495148040200) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 8707809048879858073636) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3691192343) (lf 1008889885857677336) (lf 3691192343) (lf 3691192343)) (node (lf 33539064422427) (lf 972882532268441612) (lf 33539064422427) (lf 33539064422427)) (node (lf 1876163) (lf 7748299120674179547148) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 9002920932959310135346) (lf 3293443) (lf 3293443))) (node (node (lf 121506572230797) (lf 426030) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736550504384708614) (lf 860285396771553322) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742763) (lf 8117477196528920117260) (lf 7315742763) (lf 7315742763)) (node (lf 3522881) (lf 9003056046445689634876) (lf 3522881) (lf 3522881))) (node (node (lf 10773348927598900822020) (lf 13423296570) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1071978770998018190) (lf 945866985240674378) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986667575) (lf 8707754996888236507156) (lf 7986667575) (lf 7986667575)) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 15033983072) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1008926169741606976) (lf 1400875) (lf 1400875)) (node (lf 120410953375891) (lf 1062968266563772504) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445950812216) (lf 8707610890496253411364) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1946263563) (lf 16643981328) (lf 1946263563) (lf 1946263563)) (node (lf 64325255864341) (lf 129755190755423) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718605853) (lf 1062947375842476040) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131196) (lf 7231970444888118886438) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84628054252200188107210772) (lf 1008889886931681304) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723570860061) (lf 972882532805312532) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 6567788564747913576460) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 8707746009480191049784) (lf 3490077) (lf 3490077))) (node (node (lf 221207) (lf 123151745286196) (lf 221207) (lf 221207)) (node (lf 1044953874296258756) (lf 882810542673657912) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584210991) (lf 7231862348601457147924) (lf 7584210991) (lf 7584210991)) (node (lf 3490135) (lf 8707908146763358076998) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630814725) (lf 85766202163216) (lf 4630814725) (lf 4630814725)) (node (lf 15906201741) (lf 16644636792) (lf 15906201741) (lf 15906201741)) (node (lf 9076798002144061571222) (lf 738667307118723080) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956054201) (lf 8117396144929766834212) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5570453523) (lf 7600761203478323494936) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669491) (lf 115455096930312) (lf 135802102669491) (lf 135802102669491)) (node (lf 778331) (lf 1044938474622779400) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 7305793452179133595690) (lf 2105535) (lf 2105535))) (node (node (lf 3959660571) (lf 900822190524940316) (lf 3959660571) (lf 3959660571)) (node (lf 516143) (lf 891817740586237988) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 6936804511016068513804) (lf 7047274535) (lf 7047274535)) (node (lf 3326251) (lf 9003002001051137835064) (lf 3326251) (lf 3326251))) (node (node (lf 1564815) (lf 16912449588) (lf 1564815) (lf 1564815)) (node (lf 761931) (lf 1062952873400983612) (lf 761931) (lf 761931)) (node (lf 16443662547) (lf 8117333085738890510356) (lf 16443662547) (lf 16443662547)) (node (lf 3260771) (lf 8560280160873489334360) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11208351879) (lf 7516618768) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 1008919573745631310) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311441666201) (lf 801722100888010760) (lf 119311441666201) (lf 119311441666201)) (node (lf 16980599003) (lf 8707745998485074772004) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182836929063844724740) (lf 900819991233216536) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524816023605) (lf 801717705861644300) (lf 66524816023605) (lf 66524816023605)) (node (lf 1153045214564941984) (lf 1098999263142838280) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969217) (lf 7969840214434912895026) (lf 8657969217) (lf 8657969217))) (node (node (lf 51131384569883) (lf 117658213859356) (lf 51131384569883) (lf 51131384569883)) (node (lf 1613893) (lf 860280998456541222) (lf 1613893) (lf 1613893)) (node (lf 1621361844068098150) (lf 9002857861673805905932) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3277113) (lf 9002920938456868274236) (lf 3277113) (lf 3277113))) (node (node (lf 303139) (lf 117659958689846) (lf 303139) (lf 303139)) (node (lf 6241689613) (lf 1098986069003329604) (lf 6241689613) (lf 6241689613)) (node (lf 13724936103172250566708) (lf 7231970434992514236436) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3342709))) (node (node (node (lf 2885804043) (lf 123151745286160) (lf 2885804043) (lf 2885804043)) (node (lf 8929061901273685835922) (lf 16912449648) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139091) (lf 945846087204503560) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852565098911132447113276) (lf 9002983975657512042532) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10268893331) (lf 13423018008) (lf 10268893331) (lf 10268893331)) (node (lf 103916399648939) (lf 1044940126306500620) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892515) (lf 8707529812508821061644) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 8560280139982768406578) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682645) (lf 837769590141796404) (lf 121506840682645) (lf 121506840682645)) (node (lf 127008023060679) (lf 945860936517435434) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846266603) (lf 8707809035685718540300) (lf 16846266603) (lf 16846266603)) (node (lf 3260741) (lf 8560199085085080240196) (lf 3260741) (lf 3260741))) (node (node (lf 1368103) (lf 138550948364346) (lf 1368103) (lf 1368103)) (node (lf 647185) (lf 1044946171204460618) (lf 647185) (lf 647185)) (node (lf 16712130743) (lf 9002920916466635718676) (lf 16712130743) (lf 16712130743)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 1597456) (lf 155653) (lf 155653)) (node (lf 15503646887) (lf 138551887888448) (lf 15503646887) (lf 15503646887)) (node (lf 794641) (lf 972892981051457618) (lf 794641) (lf 794641)) (node (lf 16577650871) (lf 8707854076080038838292) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403029131) (lf 1638416) (lf 10403029131) (lf 10403029131)) (node (lf 33538661834789) (lf 1117010363386036310) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956933029675210) (lf 1098968476816801800) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180253) (lf 9003056033251550101540) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429642899) (lf 113259898847256) (lf 14429642899) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 1098955282677751820) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 6789140486433576091660) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 9003074055346641010738) (lf 3244301) (lf 3244301))) (node (node (lf 121508719730837) (lf 100063074762804) (lf 121508719730837) (lf 121508719730837)) (node (lf 7896134315035445444742) (lf 860290894866645042) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250187) (lf 9002983962463372509196) (lf 16846250187) (lf 16846250187)) (node (lf 3260743) (lf 8707836088069808390212) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 702645106632753168) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 136347495825472) (lf 12550758539) (lf 12550758539)) (node (lf 1089990970752647314) (lf 1062970471157170268) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554777) (lf 6936777502612443775012) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85771370446980) (lf 1117010363385823248) (lf 85771370446980) (lf 85771370446980)) (node (lf 93091568025198314593337380) (lf 105014366601224) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103322218715) (lf 945857082320945160) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056891) (lf 8707745999584586399782) (lf 1056891) (lf 1056891))) (node (node (lf 101715631349909) (lf 819740897712701468) (lf 101715631349909) (lf 101715631349909)) (node (lf 11658900736126696767516) (lf 1062930883168428052) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16443613413) (lf 9002758782482003574796) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 7969903268128231079992) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572614215221262) (lf 13422690356) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7181295691) (lf 1062950674377728056) (lf 7181295691) (lf 7181295691)) (node (lf 131407344877774) (lf 8707601874500905631764) (lf 131407344877774) (lf 131407344877774)) (node (lf 3342681) (lf 8117540281008563880010) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13221666949) (lf 1134992876326060048) (lf 13221666949) (lf 13221666949)) (node (lf 1941693) (lf 1008926176720978010) (lf 1941693) (lf 1941693)) (node (lf 53332287348761) (lf 891789696731021320) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445854497302006923448) (lf 7453331372673524531236) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12013723795) (lf 819738698689445912) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 129755190755336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827031) (lf 1098986069003108360) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 9003001993354556440618) (lf 2023615) (lf 2023615))) (node (node (lf 10537361547) (lf 109961632284700) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 945846088077295652) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257863) (lf 7969822179145682452492) (lf 15638257863) (lf 15638257863)) (node (lf 3522863) (lf 7969876248729490063420) (lf 3522863) (lf 3522863))) (node (node (lf 6509830173) (lf 138546787516468) (lf 6509830173) (lf 6509830173)) (node (lf 5033730061) (lf 909834883244310596) (lf 5033730061) (lf 5033730061)) (node (lf 16309182643) (lf 8117369114535909539860) (lf 16309182643) (lf 16309182643)) (node (lf 3228009) (lf 9003074076237361938520) (lf 3228009) (lf 3228009)))) (node (node (node (lf 891803995751956615) (lf 100063074762768) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 63225878437907) (lf 123159664394326) (lf 63225878437907) (lf 63225878437907)) (node (lf 136903761928345) (lf 990873288056143880) (lf 136903761928345) (lf 136903761928345)) (node (lf 16846250171) (lf 8707755005684329529380) (lf 16846250171) (lf 16846250171))) (node (node (lf 702645114753925252) (lf 9150404799263056248856) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16711622839) (lf 882782499154460684) (lf 16711622839) (lf 16711622839)) (node (lf 942183) (lf 6124985642184786214924) (lf 942183) (lf 942183)) (node (lf 141304157634784) (lf 7969876243231931924530) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 85837127537679366701088780) (lf 138548935098396) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1026930679425286276) (lf 882796792805621798) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 8707745985290935238668) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244349) (lf 8560262131081817030716) (lf 3244349) (lf 3244349))) (node (node (lf 1368227) (lf 9150593966940080570422) (lf 1368227) (lf 1368227)) (node (lf 131405532717255) (lf 990900776048754758) (lf 131405532717255) (lf 131405532717255)) (node (lf 138555110105330) (lf 8560136008302017871892) (lf 138555110105330) (lf 138555110105330)) (lf 3506553)))) (node (node (node (node (lf 548883) (lf 102259078152244) (lf 548883) (lf 548883)) (node (lf 1515687) (lf 14362001472) (lf 1515687) (lf 1515687)) (node (lf 1728595) (lf 1062964973599031378) (lf 1728595) (lf 1728595)) (node (lf 66528440393817) (lf 6272640672762163413028) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 13624270987) (lf 13825064976) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 9298276025712291807322) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956382669815962) (lf 1098971775351734280) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719037) (lf 7231925408891845099558) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7896026202252887867526) (lf 123155503644696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227823600260169882) (lf 860285395295158292) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 7453223273088327909388) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 8560136028093227171896) (lf 3277077) (lf 3277077))) (node (node (lf 8117414157133615939732) (lf 109963645501492) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 119310502125765) (lf 945860937054306354) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584194667) (lf 8707908114877520871436) (lf 7584194667) (lf 7584194667)) (node (lf 3162451) (lf 8707908145663846449220) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2483101701) (lf 109961363521552) (lf 2483101701) (lf 2483101701)) (node (lf 1400997) (lf 981897981886939214) (lf 1400997) (lf 1400997)) (node (lf 119311441748167) (lf 1062977068226936936) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956283625) (lf 8560090981101837107236) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13892706439) (lf 123152819290128) (lf 13892706439) (lf 13892706439)) (node (lf 30239992635415) (lf 105015306240008) (lf 30239992635415) (lf 30239992635415)) (node (lf 138553499295962) (lf 1098979471933243400) (lf 138553499295962) (lf 138553499295962)) (node (lf 1007711) (lf 8707836071577133973542) (lf 1007711) (lf 1007711))) (node (node (lf 828750302635278484) (lf 10469408796) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 139100906021021) (lf 860280998322323492) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443547813) (lf 6936777489418304241676) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 7969939296925250109496) (lf 3326245) (lf 3326245))) (node (node (lf 1564833) (lf 113257214492724) (lf 1564833) (lf 1564833)) (node (lf 129206509461643) (lf 909830485197799484) (lf 129206509461643) (lf 129206509461643)) (node (lf 1990771) (lf 6936723450620822208532) (lf 1990771) (lf 1990771)) (node (lf 3375457) (lf 8707854105766852788298) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1006706695) (lf 102258474123280) (lf 1006706695) (lf 1006706695)) (node (lf 15906349197) (lf 117661569302606) (lf 15906349197) (lf 15906349197)) (node (lf 1549291054346977304) (lf 990868890009567240) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 8389615723) (lf 8560136017098110894116) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161436819) (lf 10200973336) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 860268902083624972) (lf 35737953558581) (lf 35737953558581)) (node (lf 106390194929471084095537184) (lf 1098989367538040840) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105473) (lf 7231952437086679138354) (lf 2105473) (lf 2105473))) (node (node (lf 14698111123) (lf 1116978477548437532) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 1044940127917113380) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 9002839847275296391180) (lf 16577781959) (lf 16577781959)) (node (lf 3309875) (lf 9002893916859104002108) (lf 3309875) (lf 3309875))) (node (node (lf 4362346513) (lf 1008906378532094006) (lf 4362346513) (lf 4362346513)) (node (lf 761925) (lf 990899682979577924) (lf 761925) (lf 761925)) (node (lf 68727329415221) (lf 6936804515414115024916) (lf 68727329415221) (lf 68727329415221)) (node (lf 3244397) (lf 9003074085033454960744) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1188959098322862084) (lf 1008908577555300368) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 133603213631667) (lf 123159932829786) (lf 133603213631667) (lf 133603213631667)) (node (lf 1117012018962432152) (lf 747687700647411720) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 68727732019261) (lf 8707773020082839044132) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85771907383428) (lf 109961363849240) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 909804096918732812) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 6936642381429482881036) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 8707755013380910923826) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 100059182432302) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504854511682) (lf 1062954526560845862) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1117020816129425608) (lf 8707754992490189996044) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408193) (lf 8707854098070271393852) (lf 3408193) (lf 3408193))) (node (node (lf 1315079680977813508) (lf 12482773050) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1071978770998051014) (lf 1062958370959122502) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023543) (lf 8707745989688981749780) (lf 2023543) (lf 2023543)) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 1638435) (lf 1204357) (lf 1204357)) (node (lf 15637880997) (lf 16643981376) (lf 15637880997) (lf 15637880997)) (node (lf 12470512453668770955282) (lf 990910678095855704) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528305946681) (lf 7969741127546529169444) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7453250302387237781643) (lf 14630469648) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524332597) (lf 107764958093380) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332555816989) (lf 972875381952888840) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664395965) (lf 6936804525309719674918) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 48929945329673) (lf 8265123213309972791320) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723839311931) (lf 891794096455729172) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693605) (lf 8560027917512914272268) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 7969876246530466807864) (lf 3424537) (lf 3424537))) (node (node (lf 270363) (lf 1135009369000722484) (lf 270363) (lf 270363)) (node (lf 1044953874296258756) (lf 1062947375842844722) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16980484331) (lf 6567779561946705330196) (lf 16980484331) (lf 16980484331)) (node (lf 3342675) (lf 8707809067571555745862) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4630618117) (lf 83570400100368) (lf 4630618117) (lf 4630618117)) (node (lf 12684976293) (lf 14631370842) (lf 12684976293) (lf 12684976293)) (node (lf 119311441649815) (lf 1099008064269221996) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238713) (lf 7231952429390097743908) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3422724115) (lf 138546787516432) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 108858027065352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553499295900) (lf 945859281344233480) (lf 138553499295900) (lf 138553499295900)) (node (lf 2105591) (lf 9003074048749571244070) (lf 2105591) (lf 2105591))) (node (node (lf 972878685320454294) (lf 1134992876326256668) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 532543) (lf 846766896274964516) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 8560090967907697573900) (lf 7449944167) (lf 7449944167)) (node (lf 3326247) (lf 8707836081472738623544) (lf 3326247) (lf 3326247))) (node (node (lf 1826971) (lf 15033172020) (lf 1826971) (lf 1826971)) (node (lf 1053962173196812426) (lf 1044940129527726140) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7718199347) (lf 8707610881700160389140) (lf 7718199347) (lf 7718199347)) (node (lf 3514795) (lf 8707854110164899299410) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 426000) (lf 2617368583) (lf 2617368583)) (node (lf 11142112669538808283150) (lf 138552290541646) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 136904298930391) (lf 738671705165299720) (lf 136904298930391) (lf 136904298930391)) (node (lf 8255135803) (lf 7969876235535350530084) (lf 8255135803) (lf 8255135803))) (node (node (lf 83417800140907063963435012) (lf 1116976278525083672) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524816023607) (lf 860278797688422412) (lf 66524816023607) (lf 66524816023607)) (node (lf 1153045214564942040) (lf 1062968266563715080) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658034801) (lf 8707691962986127622194) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 109961632677916) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 1062939679261450276) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 8117414146134136815628) (lf 1908841) (lf 1908841)) (node (lf 3408183) (lf 7748542341442337062972) (lf 3408183) (lf 3408183))) (node (node (lf 15100813469) (lf 13423263798) (lf 15100813469) (lf 15100813469)) (node (lf 761869) (lf 1062957277017636932) (lf 761869) (lf 761869)) (node (lf 13724936103172250681396) (lf 8560117993903508357140) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3195253))) (node (node (node (lf 1138699) (lf 113254932676624) (lf 1138699) (lf 1138699)) (node (lf 1089973376620322978) (lf 136354475212896) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278219) (lf 846766893925957640) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 8117540260117842952228) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838675991) (lf 83570400428056) (lf 5838675991) (lf 5838675991)) (node (lf 67623924949035) (lf 972854491702034444) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876131) (lf 7969660049559096819724) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 8117540267814424346674) (lf 3318163) (lf 3318163))) (node (node (lf 121508719730843) (lf 138546787024942) (lf 121508719730843) (lf 121508719730843)) (node (lf 118211393167559) (lf 860290894329774122) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255266859) (lf 8560199054298754662412) (lf 8255266859) (lf 8255266859)) (node (lf 3547567) (lf 9003074060844199149628) (lf 3547567) (lf 3547567))) (node (node (lf 10773348927598900822020) (lf 1135017069743407162) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8781650092016033906830) (lf 972888583004946506) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130803) (lf 9002902902068126203924) (lf 16712130803) (lf 16712130803)) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 917539) (lf 1335431) (lf 1335431)) (node (lf 32438747488267) (lf 1135026961187029056) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605361344659) (lf 1098997069152944216) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643491687329514818043960) (lf 9002758795676143108132) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1946296333) (lf 16912449552) (lf 1946296333) (lf 1946296333)) (node (lf 33538661720085) (lf 105012755791880) (lf 33538661720085) (lf 33538661720085)) (node (lf 8389402717) (lf 1098976173398310920) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345000124) (lf 8560136018197622521894) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 84628054252200188107210760) (lf 9150593950447406153752) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35738221977629) (lf 990873288258060308) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906709733) (lf 6936723446222775697420) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 9002893914660080746552) (lf 3522845) (lf 3522845))) (node (node (lf 221199) (lf 7516717108) (lf 221199) (lf 221199)) (node (lf 127557845983430) (lf 882806688410271800) (lf 127557845983430) (lf 127557845983430)) (node (lf 7449960527) (lf 7453223277486374420500) (lf 7449960527) (lf 7449960527)) (node (lf 3178841) (lf 9003056051943247773766) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10000375941) (lf 109961631989776) (lf 10000375941) (lf 10000375941)) (node (lf 1548453) (lf 16913072252) (lf 1548453) (lf 1548453)) (node (lf 9076798002144061472918) (lf 801717702841434120) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812360920) (lf 8560118002699601379364) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10134659219) (lf 85772107743256) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 118753631862792) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 1062952873400696840) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 7748515309948968140842) (lf 2056439) (lf 2056439))) (node (node (lf 6107144219) (lf 102265050841116) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 891802892548751396) (lf 1564859) (lf 1564859)) (node (lf 7986798631) (lf 7231952416195958210572) (lf 7986798631) (lf 7986798631)) (node (lf 3359023) (lf 8707908139066776682552) (lf 3359023) (lf 3359023))) (node (node (lf 8191210140627507527822) (lf 1008923970718318644) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 893003) (lf 1098983325056270396) (lf 893003) (lf 893003)) (node (lf 16443662515) (lf 6789203541226405904404) (lf 16443662515) (lf 16443662515)) (node (lf 3309923) (lf 8707854113463434182744) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355835527) (lf 138546787024912) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 9150593980134220103758) (lf 1466419) (lf 1466419)) (node (lf 136903762043033) (lf 828743699054886920) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980598971) (lf 9002893903664964468772) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182836931262867980292) (lf 7600878297068635340824) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524279119897) (lf 860288693293219852) (lf 66524279119897) (lf 66524279119897)) (node (lf 1153045214564909216) (lf 1062977062656868360) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8657838145) (lf 8117414167024857743410) (lf 8657838145) (lf 8657838145))) (node (node (lf 18143888187405) (lf 119857237147676) (lf 18143888187405) (lf 18143888187405)) (node (lf 1459221259480481796) (lf 860285396503117862) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621361844068098148) (lf 7453367388276404027404) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3359035) (lf 7969939299124273365052) (lf 3359035) (lf 3359035))) (node (node (lf 319523) (lf 123157516910646) (lf 319523) (lf 319523)) (node (lf 7315431437) (lf 909835989198389318) (lf 7315431437) (lf 7315431437)) (node (lf 139104933028083) (lf 7305757411287486660628) (lf 139104933028083) (lf 139104933028083)) (lf 3252619))) (node (node (node (lf 5033287691) (lf 7516717072) (lf 5033287691) (lf 5033287691)) (node (lf 33538930286643) (lf 138555109113976) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733439131) (lf 972867685371379720) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792886373586534460) (lf 8560280132286187012132) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10268893319) (lf 963880281621315608) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393267) (lf 1044912086343999500) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990891) (lf 9002677717688710758412) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 8707854092572713254962) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682637) (lf 100059853537332) (lf 121506840682637) (lf 121506840682637)) (node (lf 118210990497927) (lf 972882534281707562) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726091) (lf 9002956940865608237068) (lf 15906726091) (lf 15906726091)) (node (lf 3293509) (lf 8707773037675025088580) (lf 3293509) (lf 3293509))) (node (node (lf 30239724199943) (lf 1638464) (lf 30239724199943) (lf 30239724199943)) (node (lf 7584096335) (lf 1062960575552520266) (lf 7584096335) (lf 7584096335)) (node (lf 16577880279) (lf 8117540251321749930004) (lf 16577880279) (lf 16577880279)) (lf 3473791))))) (node (node (node (node (node (lf 548869) (lf 83570400190488) (lf 548869) (lf 548869)) (node (lf 1035927981061849222) (lf 13825065024) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 925713) (lf 990907373118521426) (lf 925713) (lf 925713)) (node (lf 9150697582724241866934) (lf 8707908119275567382548) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11476770955) (lf 117661166649360) (lf 11476770955) (lf 11476770955)) (node (lf 33538661834773) (lf 1135024762163953750) (lf 33538661834773) (lf 33538661834773)) (node (lf 8191345281055680184474) (lf 801731996492808200) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067049149) (lf 9003074047650059616292) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12282159239) (lf 9150512885654113337368) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 860277698713649172) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 6936714439023520940044) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 7231970454783723536440) (lf 3293453) (lf 3293453))) (node (node (lf 121508719730829) (lf 1116992771199516724) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486430125394151096454) (lf 882810542271004722) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250155) (lf 8560280119092047478796) (lf 16846250155) (lf 16846250155)) (node (lf 3293511) (lf 9002983993249698086980) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 83566373568528) (lf 1089541) (lf 1089541)) (node (lf 15772115115) (lf 1135043453861691456) (lf 15772115115) (lf 15772115115)) (node (lf 1761367) (lf 1062970465587028060) (lf 1761367) (lf 1761367)) (node (lf 136905775554745) (lf 7231925407792333471780) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3154255887) (lf 1135024762163740688) (lf 3154255887) (lf 3154255887)) (node (lf 93091568025198314593337364) (lf 90166329114632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709890977949) (lf 972878680487821320) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056887) (lf 9002893904764476096550) (lf 1056887) (lf 1056887))) (node (node (lf 119307817394325) (lf 837755296490618908) (lf 119307817394325) (lf 119307817394325)) (node (lf 11658900734477227950108) (lf 1098983322371915796) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15906676933) (lf 8560054939110678544396) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 8117477220718175928376) (lf 3227941) (lf 3227941))) (node (node (lf 1319067) (lf 138551887888436) (lf 1319067) (lf 1319067)) (node (lf 6107521035) (lf 1098983324787834936) (lf 6107521035) (lf 6107521035)) (node (lf 62129856946281) (lf 9002749779680795328532) (lf 62129856946281) (lf 62129856946281)) (node (lf 3391835) (lf 8560262138778398425162) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 376848) (lf 13221798021) (lf 13221798021)) (node (lf 1941645) (lf 1117012567778066522) (lf 1941645) (lf 1941645)) (node (lf 66526426882073) (lf 909804095508938760) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445854496202495295672) (lf 7748479277853414228004) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14161207443) (lf 837753097467363352) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 129749620613128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827023) (lf 1044943972181000200) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 9003056036550084984874) (lf 1958111) (lf 1958111))) (node (node (lf 12550643867) (lf 10469507100) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601568) (lf 972882533879054372) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257831) (lf 8117396131735627300876) (lf 15638257831) (lf 15638257831)) (node (lf 3162419) (lf 8117450201319434911804) (lf 3162419) (lf 3162419))) (node (node (lf 2214797329) (lf 109963377115190) (lf 2214797329) (lf 2214797329)) (node (lf 7315628107) (lf 945863686705791044) (lf 7315628107) (lf 7315628107)) (node (lf 9224480056519836713138) (lf 8560090972305744085012) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3260777) (lf 8707908158857985982556) (lf 3260777) (lf 3260777)))) (node (node (node (lf 13745036271623) (lf 1116992771199516688) (lf 13745036271623) (lf 13745036271623)) (node (lf 92487031301390908245950482) (lf 14362214486) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1117015867454570696) (lf 1044916484389896200) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846119099) (lf 7969903257133114802212) (lf 16846119099) (lf 16846119099))) (node (node (lf 702645114753925252) (lf 837753097870065688) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 136901614297241) (lf 891817738975625228) (lf 136901614297241) (lf 136901614297241)) (node (lf 942187) (lf 6272559594774731063308) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 8560172053591711318066) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280084) (lf 1008892085954936860) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1026930679425286276) (lf 891817740720455718) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712016101) (lf 9002893890470824935436) (lf 16712016101) (lf 16712016101)) (node (lf 3277117) (lf 8707836083671761879100) (lf 3277117) (lf 3277117))) (node (node (lf 1400995) (lf 1116992771199991862) (lf 1400995) (lf 1400995)) (node (lf 113813078204559) (lf 1044943978019749958) (lf 113813078204559) (lf 113813078204559)) (node (lf 136355885498596) (lf 8707709960891962720276) (lf 136355885498596) (lf 136355885498596)) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 4496818228) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1908903) (lf 14630469696) (lf 1908903) (lf 1908903)) (node (lf 12470512453668972421186) (lf 1062964968028889170) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 70926621122665) (lf 6936723459416915230756) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 11476885643) (lf 113257214492688) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412501) (lf 1117015860944175200) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810525) (lf 828760191729549320) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 7969795171841569341478) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1253401) (lf 10201464856) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 860290892853379092) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 7748371178268217606156) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 8707709980683172020280) (lf 3293461) (lf 3293461))) (node (node (lf 8117414157133615939724) (lf 12482723892) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 128106595147973) (lf 972882534818578482) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389501035) (lf 9003056020057410568204) (lf 8389501035) (lf 8389501035)) (node (lf 3195219) (lf 9003056050843736145988) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4630585349) (lf 927825091356721168) (lf 4630585349) (lf 4630585349)) (node (lf 1548459) (lf 1008919579651211342) (lf 1548459) (lf 1548459)) (node (lf 135804250415315) (lf 1062977062656868447) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303956283609) (lf 8707664933691781955620) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 113259295359110) (lf 1117015860944044048) (lf 113259295359110) (lf 113259295359110)) (node (lf 65424633258023) (lf 107764957872136) (lf 65424633258023) (lf 65424633258023)) (node (lf 123160135155868) (lf 882808885621522440) (lf 123160135155868) (lf 123160135155868)) (node (lf 974943) (lf 9002983976757023670310) (lf 974943) (lf 974943))) (node (node (lf 972865490711134356) (lf 981870486713958428) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 16980091037) (lf 860285396368900132) (lf 16980091037) (lf 16980091037)) (node (lf 15369543845) (lf 7231925394598193938444) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 8707809059874974351416) (lf 3162407) (lf 3162407))) (node (node (lf 1269911) (lf 1135020364117164084) (lf 1269911) (lf 1269911)) (node (lf 1053962173398212802) (lf 945859282216828988) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679251) (lf 7231871355800711905300) (lf 7852679251) (lf 7852679251)) (node (lf 3408225) (lf 8707908148962381332554) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1543577607) (lf 4295393296) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877562298508) (lf 119860592590926) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12691900407449987498008) (lf 1044912086343319560) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8389615707) (lf 8707709969688055742500) (lf 8389615707) (lf 8389615707))) (node (node (lf 7748434236364146507923) (lf 963853888912785432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 666609717040283660) (lf 31339772813337) (lf 31339772813337)) (node (lf 141302345474265) (lf 990907372917112840) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658067577) (lf 7969822200036403380274) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627467) (lf 1134992876326354972) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 1044925280483532836) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 7231970430594467725324) (lf 16577781927) (lf 16577781927)) (node (lf 3375413) (lf 8117459208518689669180) (lf 3375413) (lf 3375413))) (node (node (lf 6509830161) (lf 100063074844726) (lf 6509830161) (lf 6509830161)) (node (lf 892997) (lf 990899676537126980) (lf 892997) (lf 892997)) (node (lf 68727597867061) (lf 7231952420594004721684) (lf 68727597867061) (lf 68727597867061)) (lf 3285391))) (node (node (node (lf 1188963496369373188) (lf 102262098051088) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 133602945163411) (lf 14630649946) (lf 133602945163411) (lf 133602945163411)) (node (lf 9150593986187843141784) (lf 765702099425329160) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 68727329366109) (lf 9002920925262728740900) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85772108734596) (lf 927825091357048856) (lf 85772108734596) (lf 85772108734596)) (node (lf 33539064487979) (lf 945860934504169484) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 7305577262904345001996) (lf 1925349) (lf 1925349)) (node (lf 3252619) (lf 9002902918560800620594) (lf 3252619) (lf 3252619))) (node (node (lf 103914386186389) (lf 102258474123310) (lf 103914386186389) (lf 103914386186389)) (node (lf 12027664488512300269574) (lf 1062940778773078054) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 9002902897670079692812) (lf 1925227) (lf 1925227)) (node (lf 3440961) (lf 9003002003250161090620) (lf 3440961) (lf 3440961))) (node (node (lf 1315106070263537698) (lf 1008908577555349562) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 999912930287337614) (lf 1098987173548294214) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147479) (lf 9002893894868871446548) (lf 8121147479) (lf 8121147479)) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 13825761358) (lf 1335429) (lf 1335429)) (node (lf 1908921) (lf 16912449600) (lf 1908921) (lf 1908921)) (node (lf 102158438020456222074355730) (lf 990910671653404760) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66527500640313) (lf 8117315080136474017828) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1155085) (lf 15033171984) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 115461539487826) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389369947) (lf 990889780730806280) (lf 8389369947) (lf 8389369947)) (node (lf 139104127525053) (lf 7969822193439333613606) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 48932092846101) (lf 981868289167409176) (lf 48932092846101) (lf 48932092846101)) (node (lf 33539064504349) (lf 909832138022010900) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852564549) (lf 8707601870102859120652) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 8117450199120411656248) (lf 3490073) (lf 3490073))) (node (node (lf 270359) (lf 13422297140) (lf 270359) (lf 270359)) (node (lf 118760746303684) (lf 1098983324385181746) (lf 118760746303684) (lf 118760746303684)) (node (lf 16980484325) (lf 6789140490831622602772) (lf 16980484325) (lf 16980484325)) (node (lf 3359063) (lf 8707854103567829532742) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483200005) (lf 1116976278524854288) (lf 2483200005) (lf 2483200005)) (node (lf 15906201765) (lf 15034024032) (lf 15906201765) (lf 15906201765)) (node (lf 9076798002144061571270) (lf 1099008059235991647) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641107641) (lf 7453313358275015016484) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5570207763) (lf 702645108243398680) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 111063492804616) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 972880879511109640) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 7231952432688632627242) (lf 2105583) (lf 2105583))) (node (node (lf 972878685320454292) (lf 100066027552796) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 516155) (lf 882810541331480612) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 8707664920497642422284) (lf 7986815079) (lf 7986815079)) (node (lf 3162411) (lf 9002983986652628320312) (lf 3162411) (lf 3162411))) (node (node (lf 1237135) (lf 917556) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 1044938474623066172) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 9002758786880050085908) (lf 16577896691) (lf 16577896691)) (node (lf 3162467) (lf 8707908153360427843666) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2617434119) (lf 117653515960336) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594852390) (lf 8043744299713359953998) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 123709622509721) (lf 747678904554258440) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980599027) (lf 8117450188125295378468) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182728842672787832836) (lf 1134990677303001112) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136281) (lf 860280996711710732) (lf 66524279136281) (lf 66524279136281)) (node (lf 1013431976714764448) (lf 1098997064119549960) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658034785) (lf 9002839868166017318962) (lf 8658034785) (lf 8658034785))) (node (node (lf 15944730714125) (lf 113260167282716) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663171) (lf 1098983323445657636) (lf 1663171) (lf 1663171)) (node (lf 1621357445551800420) (lf 8560136003903971360780) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3424567) (lf 8560199080687033729084) (lf 3424567) (lf 3424567))) (node (node (lf 15100813465) (lf 1117002670965456950) (lf 15100813465) (lf 15100813465)) (node (lf 892941) (lf 1062957271447494724) (lf 892941) (lf 892941)) (node (lf 13724918087124272316468) (lf 8707691946493453205524) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3277173))) (node (node (node (lf 2885787659) (lf 524304) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177395601554) (lf 138553498501216) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608357357895706) (lf 882795691481792520) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 8560262117887677497380) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691175955) (lf 1116976278525181976) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 990896930777956364) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 8117234002149041668108) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 8560262125584258891826) (lf 3326211) (lf 3326211))) (node (node (lf 88521223348365) (lf 15033172014) (lf 88521223348365) (lf 88521223348365)) (node (lf 127007486189767) (lf 882810541734133802) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181262891) (lf 8707773006888699510796) (lf 7181262891) (lf 7181262891)) (node (lf 3178821) (lf 7969903274725300846660) (lf 3178821) (lf 3178821))) (node (node (lf 1351813) (lf 123157785346106) (lf 1351813) (lf 1351813)) (node (lf 794703) (lf 972888576562495562) (lf 794703) (lf 794703)) (node (lf 16712130791) (lf 8560199058696801173524) (lf 16712130791) (lf 16712130791)) (lf 3539325)))) (node (node (node (node (lf 1204363) (lf 1335408) (lf 1204363) (lf 1204363)) (node (lf 58827831894059) (lf 123152819290176) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089990970954113218) (lf 1098997064119607384) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643749955258445145505848) (lf 6789167521225479897124) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9887580933094851559428) (lf 981902372551442448) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325524299813) (lf 76972189384712) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510321693) (lf 846777889042399240) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513899808129212) (lf 8707709970787567370278) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101715094462613) (lf 9298167903037351002136) (lf 101715094462613) (lf 101715094462613)) (node (lf 68723839311925) (lf 1044940126843371540) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443580645) (lf 7231871351402665394188) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 7969885253729721565240) (lf 3490079) (lf 3490079))) (node (node (lf 778267) (lf 136347495432244) (lf 778267) (lf 778267)) (node (lf 127557845983428) (lf 945860937456959544) (lf 127557845983428) (lf 127557845983428)) (node (lf 7449731119) (lf 7969732111551181389844) (lf 7449731119) (lf 7449731119)) (node (lf 3211609) (lf 9003074066341757288518) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11074117765) (lf 10469212176) (lf 11074117765) (lf 11074117765)) (node (lf 1351821) (lf 1008923977697722454) (lf 1351821) (lf 1351821)) (node (lf 9076798001593970114710) (lf 828739301008310280) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360888) (lf 8707691955289546227748) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10403094675) (lf 8264843990133075312664) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 120959097602056) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 1098981670956531720) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 8560172049193664806954) (lf 2056431) (lf 2056431))) (node (node (lf 3959644179) (lf 8264979100320919928860) (lf 3959644179) (lf 3959644179)) (node (lf 1564855) (lf 909832139095752740) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 7305739392490930634764) (lf 6912794663) (lf 6912794663)) (node (lf 3440943) (lf 9003056044246666379320) (lf 3440943) (lf 3440943))) (node (node (lf 2214830105) (lf 1135024762163740724) (lf 2214830105) (lf 2214830105)) (node (lf 614413) (lf 891820491177246788) (lf 614413) (lf 614413)) (node (lf 16577880243) (lf 6936777493816350752788) (lf 16577880243) (lf 16577880243)) (node (lf 3342691) (lf 9003002018643323879512) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11208417415) (lf 100059853537296) (lf 11208417415) (lf 11208417415)) (node (lf 32439284441139) (lf 1117005965339525198) (lf 32439284441139) (lf 32439284441139)) (node (lf 136904298930377) (lf 846758097832804360) (lf 136904298930377) (lf 136904298930377)) (node (lf 16846315739) (lf 7453376408669798318116) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182836931263069331460) (lf 100065759117336) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 66524816023577) (lf 860290892316508172) (lf 66524816023577) (lf 66524816023577)) (node (lf 843877) (lf 1099005860212703240) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 8560136024794692288562) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537050976269) (lf 123155772080156) (lf 33537050976269) (lf 33537050976269)) (node (lf 125907571875973) (lf 860288695038050342) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835915977) (lf 7969876222341210996748) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391803) (lf 8117513251714218213436) (lf 3391803) (lf 3391803))) (node (node (lf 352291) (lf 12214730806) (lf 352291) (lf 352291)) (node (lf 7315628045) (lf 909835982755938374) (lf 7315628045) (lf 7315628045)) (node (lf 139104933028069) (lf 7453331363877431509012) (lf 139104933028069) (lf 139104933028069)) (lf 3375481))) (node (node (node (lf 2885902347) (lf 136347495432208) (lf 2885902347) (lf 2885902347)) (node (lf 31339638579237) (lf 8265123247394833252438) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003542139083) (lf 990882084149297160) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245805) (lf 8707854084876131860516) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282175639) (lf 1008916277895102488) (lf 12282175639) (lf 12282175639)) (node (lf 102816351084699) (lf 1062954524816015372) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 6125057699778824273932) (lf 1925283) (lf 1925283)) (node (lf 3260681) (lf 9003001997752602951730) (lf 3260681) (lf 3260681))) (node (node (lf 121508719763613) (lf 109963377033268) (lf 121508719763613) (lf 121508719763613)) (node (lf 127008023109831) (lf 1062954526829281322) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726059) (lf 8117540246923703418892) (lf 15906726059) (lf 15906726059)) (node (lf 3342661) (lf 9002956971651933814852) (lf 3342661) (lf 3342661))) (node (node (lf 56628540203047) (lf 123158724870208) (lf 56628540203047) (lf 56628540203047)) (node (lf 6510206993) (lf 1062960569982378058) (lf 6510206993) (lf 6510206993)) (node (lf 16577880247) (lf 8560262109091584475156) (lf 16577880247) (lf 16577880247)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p31088 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b284fc3590186108a84ec65d0611426e1ac8422a13301bc3e4c7c90e031eac3805097814e096a84ac4eb04021cd43df430b867a0c2a849c33d0cba0c2a848c147031d423e36785cf0ced42360ef80770445292e22384451495267e4cf8119022a33aa4cfcd45022633d24c3c987133e35841e18d88933f261c4cf83c11ac9422e286835c933f0f1c4c3cd771ae60f646ae48d587aa0f441df8f78918b236446288d512fa0b7c4c348d585a60b5c4cf48c591b2235446282d51191422635e86b30c89421e080843aa10b0cf42dc85bd0619420e1e483c51f1542060d381af025d41fe19e85b90b7a0c1a83ec1df0102088a3bec7ab0ef941ee0d381af026941e605b80370546409c83bd01f01b51c3e3d5870ea0eb1a542f250738efe1c463b48710a0e30f641ed8c50a0df13dc27c8668a0db166c19d80a704b141ae36983448d470284351805b004941a628a857303be01dc825822120cf40243915065a0ae1b7c3655063822a036a3a3c7e90e8d418683085190a2a3e42830ce5b0a22397209bc5050bba1662099c133035204da159c3390565417e37487789e5b0cd4796426f804a0be413782c4a0bb02241d8505b829205141d8473d8ff61cf238cc7f10e3141660808134a0af196432b8504a0ab16042d2504381120eca81cc65b09521a7a819c0890769408e254832f0d411ece3b887b50f653cb60e883488f9b19540a082f68f87130c19e86670d950d9602283648e6f17140668276832716dc28285f70bcd06460c881a7032507ce28781f28dfb14fc02c83728df307c437ac06d0ddf1c94374c7eb0df913ce2798f330a423c5428e8647879e3cd2279cca70dd213cc79286f50a4e3cd428386471c7207c439386ef0f9a15c437c8ca70dd21bd42938f3509e63c9481c8f370ce23c241e582431a891be62d585928deb329c3238e390dd2141c0f88ca71e2a1ba42798f25069e141c39586f50efa0d72376c77706b9191e653852f1e2a1ba42798f250a520f0c79a46438c8e1ad432146e9805e00b48218f1489e71cdc27984ef0dd20d2c1a88f151e5a149c79a83b508f20f4c79846e98a0e1ba478a852f0a4e38e479a83d71a8a01040f8872d0df21e542d584f309de1cdc1da84730a0e13d439286ed0f86155c27285390a763c7c74b8063004a02cc1e98f3108f210547964ecf8b5628e23cbc11b0e271e5c3fd87128dd31ba41e68f308dd340e479b87371d9e1ddc374878d2066408c6e883d11a8a414601e8183014940ce39b84f309de0ed2767c50706b91cde65385070112351401490551e2a0d2c1ae8ca70112351401485070efa1bd439587371e6a14a40f88e388e6f1ddc37487b70e6e415478a834b01263ae40ef8075003e40e479b857320a240cc767505581123514293905387ae3cd2828c4f509e2088c1768278a09f091c6a2504d8cde17620f7c1db03dd412e0ed803303e941260aa80dca08f076c14f81f4a08b1f743e650438a5e38e2820c29f207f19c42ec503d8b56155a81cc52520723cd281dc77d0dea1cac0f850398a5640de1e78f14a06b141c0f850338aaa162c0f085070b9216c429884eb0a76082474b50318c0a042c162502f8e4607c2816c50109e20da2815c5c30cce09e2814c0b701b9409e28c82a303e94096302810b0875408e23984791e5a40861a885af016e105280fc7290e1b1f3c386501d8c4618b4365501b80820d9280cc0f50bde047430f90178e2e1ed43f25015867203cc2f882b50c3e1d4c3fd87de81df196c24440e981de005407444dd89821372809c6290c721b2a808c3570b12024c1d947d58a161bf438086ed0dea1f543e485d709ca15621b3c35307260d9a807c665060d402e27185569fb302fc05e81bc8e5f402c397436386a60d8a351c16d02ee02840de80bd1fb11a8635086b30d453f660f280a5004a05b40bb8fd89ff307a47fc43f1898e0fc239ac6f90e691cce39987878f561e1a806c35306d11e063748780a0171fa43e0500186a64002804c7e90e6d1e4600f80ec8de31bc43c84007800e0004803c53906e1401637687c28f071bb43c1500386a60d9a398c7eb0e61400629583689fff030407648f791ee34242908d148e971fa439747398e961f7439c4ffd8a7615624e8c0c301d923de291852f1ac50426082810900490be60838103004903ee07e80fb0049068e32d8149091106760d1819d0ca20be433c875d0ff61fb21a3c335068d2396045822a8bd7030413b45e58bd613c42f248d991ca23dc16e82d111b123de47289d1059e23da472c2db059a0b644724ffb9136225c22188929ff303042de82769fef06a40d7818e9feb3fd478b83c51e4d3fd61e483db1e253fce0e98ff181fe04d27f7c14502920ed27f6cfed1e520f747894fed87960f1478d4feb87ba3d0a35cc6bb0d7205c40bd81bc9fd306ac0d8818e9fcf3cec14f8e3a9fc73f8c6ac83db1ed93f8e1ee83d91aa907c60ed81f09fc3079427c826d040d3f7e7f08fdf1fc6394413f8ee29fcb1aec359822506153f867f0829504fa0a447184fe385060a647124fdf9fbe3f867f08289053e388a7f0ce41050a3b5a7efce331d960a347884fdd9e1a16ac7874fdb80b63f6602f81bc9faf0b8c07f81329fab01041b44fd3807a03b27e8cfd11fa600a40168ce29fa73f4462a803318713f460158031006e30ea7e7c1d10689) (ReplayFast.packedGroup 6 0x9d42e18488a2bb1af481582c4a2b7040c1605159858217fc13c515784be1f328aac25f05ed453607c914ca2a703041395151821610f28a7c1010879453625e83370be6097c15987590f7d452e2f982b2a2931acc35b848b03620fc20b4c71d02d11fde09d86510fee05a28a3c12901d145160809006a28706c42455141a00a1ee289fc041219944f633282270615447619e911ca2770524253818ea27313bc27e85e6a25b0894896513788a6107a89ac51f0bcd44ce0e9818ea2630d1c0b4912f8e361dc2880d10106b944b61358024a257050c0a28024a25316ec84f5127828e424a892c52b0bcd448e35a86bd0d3d4486115824ea23f17f4365511d8cc20c2488dc5bf0d95167e2cf8258a233156488bd0050e494456332830aa227196c252869ea2231b9c39181f4a1d30c84874510f8da644361a3910b8cf244263eb876ca20f038c0708024a20b010c10c50e78dc2439a881c04106c54406396877ea1ff06dc09650fd83ae136287dc2f9058d43e6333848ca1ef12d424550f581fe0b12879c03d01491fde33c871d8e3a1fda0a0c14108ed43c60d581b7025d43be07f82c6a1db149c1b050eb81ea0472874c6d3068d439e0ea84ab09b543960a4848aa1c715441c450e1827a126c3278476a12f054c333848aa1170dd41f990838d8610f283cc1c320d71b6c1a3506383ae118426e504d8e2e1dc2823c59f04b54106378877aa04f06dc09a471f8efa1c7a80cc73b0e411ef60d287bca02b0e3c21e500786ea10f27e7c3e70715200606685c504f11ffe008801b01d91ff63eb867c8d4700f435146ed8a2e1bb2137c33f04dd04de29281368df300b437c47fb888e40623fcc02b20c51fc616b90148fdf144482647eb8a3241023f4c3cb21051f8e017908a86d30d5c1b447dd8676425a3e8c33520d51ed60ed90788f570d3480347a9806e409a1b9c519208d07ce0ed81f283db076c0f64349866a0d2212cc33b04b1088e0ef82228443077c110436d869a0db219cc34d06e50ad619c82b484030774100425b8676096a12ac33b04a90ac619c82b084af0cec12b41f583b607d2134c1e104d11dd619a8fce868b0cd41a24343866a0d0a1a0c3350681104e1a8841286df0d341b74371869a0dc2207c351081d105e1a8841688230d442084477897611da37bc7750ded1dce3ba87728ec71dd43b147598eea1d623a2c7750e8906963da81a48e371ed438d47698f6a1ea238bc7b50e2d003e3b4800e8e5b1da439647038ed21c0a379c7ab0de51e8e3d587a28f171eac3c547078f561c1a3c9c7ab0f251d063e887408ea31f8c3a847998fc61e623ebc7f10fdd1e9e3f887a68ebf1fc43af47bb8ff61eea3aec7fb0eb91d4e3fd87528f9f1f3c3eb47a18f9e1e823b3c7cf0ecd1d6e3e7875a8ecb1f743b247058fba1c123cfc7eb0f3d1ede3f487b68dcf1fa4373478d8fd21e32358c7fd0d611efe40086b08f7b1ffc35847bb8ff21ac2275c7bb09d51ee63dc84ea8f6f1edc27547218f7e13aa38fc7bd09d5069638f81a48def1c840d2400f8dee003a379c6f3001d1bae375800e8dcf1b9c00750df808a403217bc33705ed10ae25e842a882b0d4420a44cd89721332866c3532199432626190c8a183074486050bb867a42ea077c4c301dd3f561a98fd4a14f0d4c8535087898a421a856c1e72159427619e909ca14b0d648524f2d8dba3cb283ec57720f9416e1ab905aa0bb0d5c82e503386ae40ca86ec515209540ae0f4902a8f9b0cdc3e6504386ae410a37ec34d0df940b6020902c86cb0d4c1b2501b86a6406a1b3c52106cd403e19e900e834712a40d143f5898e0fd286dc3571fa91216261848486c30d4c1b043b786ae0eda1d8c35707610ebe1ab83ae8bd707a42f543ef898e0fba1f6c4c707d90fce26383f285870cfc16142c7867e0b1a164c33f0591107e1ac841e861b0cf41864307867a0c1a182c33d0609081e0f2820691cb079c472427383d209ca13bc1e904ed10861ac842087130d541c4443f898a10fa21ec4c5087910ee262843a85830cfc16042c5867e0b1213dc1e904f509d60f4827484f307a413c422b83ce08aa1c5c35507150e1e1aa838687070d541c1438586aa0e121d9c35707650ed61ab83b4884b0d642124437898a10da21cc4c50871136626084d8891b130c246448989861222243c4c3090d122e261848a9fdf0d5c7f744d78982135a26ac4c109a9136e26084daa18b0d5486250c385ce430a812c4c520491cde0f48736a0630cfc81850d9808a400286bc18501d11c563f18714a1ab05bc0de479b8f6a1e6a3abc7e30ead434e0a38188a1a308fc0c450cf816a42ca2a7c70f0fb1151e2a785470c7d43362938368a197075c2308134a193054407750c780c60e6a862c0630aa20e2a1aec34b06b9430e19f85fb01fe0b12860c4b90dba13327f2c14f1fc942fe32d84a90d39108e1ac8422a17b070c189813b02cd1c763ba871ca15f074485750bb8cba0c1a85cc33f01fe0b0285bc7b10fc31f8c3f050b58d6a1af434c50b3869600e406d907306b9108e2e28422a1630514050818886f71314300837b0879108e0668422a15f12e436e84cd0f660d1a856c3570b121412855c4c108c2075c37084d886130cf418450a9834e06bc096473b8ed21cea853c04706d142960618424a147153c2a586ca84cf078413350a183a6)) (q (ReplayFast.packedGroup 6 0x1c8c39587250f021c048028b798f5601b4200855696e700b481d4ae78e5a07c2556c33d069b1624049822a810309248f1833d067e0204276850709de13c429785210a56149c103804b0032006c115827b155a2b9c5f78c31172e2d5c61a8b81069a14e40f0802d0ae607c439187810f6e0ce42da842721363042573c33d067e09ec1158b7917122cbc5c88b7317260d3429c81db005a15cc0f887230f021edc19c85af15cd2f760fa8b8b08252de636481bb17ba2de461683f307660ef45fc4b79869a16c40f0833d045614e48fe87810f6e47e43d58b7f07c215c41d98b78a3fb1c8c3e0855723f616ac5a951fb805a0a340f951f98a720d348fc4bdd8d9206ec5f583f307660ef45ee51f98f021edc3d585770ae60f841d98bfc955b2b245628ab315822a945558aad0ae60d3429c81db0b620a343db872303dd45068a08558a3ef445c2ab51f58ae61eda8f9c70f01b947c6016802b160d47be00a900ca3db13dc1d94081810209228f5c33909ca104a8f4c6f10f09479e287911903e5479628c828d03e9470e37781f0905320a416a882a971b02d414591c281371c8c39586e70e1e026c06e4b8b8f261caa573c42721362e32040d1e3067a1b240dd833f07e6429c80683610022004c00a8027008a010410384f709f2158c11583b304f602041df8b1717ba2de455b8b3f17160d340ef807700a60a2c05a86f32325020657d8acd15ce2b645758a9d15a22b5c1a681e1051602d4029808103e61bce379872aa3c70cfc8f0c55100c6081a8efc037052e044c8e151dd8afa40ca8edc0190149476639681f4a3a71cb40f751c98cd612d28d1c11900dd434629090de9f5b14e41b64b7188f240ca5b6c053016201b25b5c6110bad2da619e857f219a2d9e009822a96c714ac7ea4b6187260d825afc5bb0bc12d761c98b5b8a420d82595c33d067e2c2606685c504f52aa62be8598919314841c9901a8e8b14847ea4367808a0d9a39cd0450b25000e001800504461ce413442578b36095c3a287be916f036c2a785d6849309245848b6b16c22d6c5b38b2b03720cf40d681b304222aa40968b5f02262324463831321a222da5adc33d067e0a841438b7116ba24d62de827484932d9c59591a304922d8c5b8833f067a454c5ae86c10d76162c5b58b610d360a2433889a1126a2b56189899484932d9c59591a3067e0cf48a98b5d16c63eb45ad8b6716562db4124818515aa0f7c5b44b6d8b162dc4360833d0d762d8434d82890ce20bbc4ca4b63a3a62db45b38b2b21b22d8c1ee91c8a3a72d9c1208b2aa39308fc56a519f8ae642327d6cb67045a2caa5b5cb67047a2caa5b3d19f16ba2dac145827f050a0a345848b5f16c22dc45b382e91f5a03a2382c7050e4d3eb60c2818116d22b541ed90d916c52d9e8cf8b5d16d60a345b8828516c22aa40168b670e5607c428a91d316d92d9e554802d0e021df45b38fad16c52d9e8cf8b5d16d60a2c584827f16be0cfc1758aa9005a043c1468b7123aa06e436481bb0d8a14ac2f391c909f216ec0378ad50876012c02990db16ce475e1f8838aa3ab0cfc094919d8c6e0baa5b5d19d042e2daa8e9c6930bc9471e2dd913496d72dac28791c716c6474601d910103e5473e34885e4a39b101c42c51c7a38e2db45b591cb8b5626da8e4c0b100e5471e86680450082471c1228b60a38f2c2456a919f16ba0cf40d681b3061e057c0c4892705de08cc5ad51c58312057c494c929124e0c5449a51c381b6407c0f951c18c120baa8d5c53900a60ce28cec1eb235646ec5b18219037206b48ce8393026946fe01b80db237b407c0fa519d8a4206e40d6919ca377146c8dcc03b236b07d4395877d236946de216909ea36b00ec7d651b38a8a0e228d8c5b50176104a8d6c1b9035a04d28d5cb5f235a46aa8d7c0c301d546b619f88c50ad646a28d5c1eb043146a619f91a792fe232c1698996a33f0cf419f827504e6454c2de80b316122dc415180370a3207d439587290e1e1f3c06d919f021e182417588c516bd46960fa85d70f9e1ca28d1c24116d946862d885d6a33f0cf419f82750b5a16f42eb8b70a33b400c022812ca33716ec85251998c6e04ba8cbc31f0fa146568ca8997062a26328cac319063e27aa517c31501f217cc12f82cd05661f44445c7530ed522263b987be9107222c4418a2f08022222441c40907fa220a445c88b14620ffc524511b8b86446a8c9c03703d94646373870901b5463e0d7848ca31b0404097518b805a146414c918980de1bbc0fa518782a6199c24451858dc619028c1c32b212546062f980f9056945fe3ab8760a2fb1cb43904fad8a360d723fbc31b0fed292e2238a6491ff23fc5258a3e9487042c21f48fd9f5a290c22488fc9f5b110c22289029ef317bc30d414382860622065c9870fd23de41ee8fac818f032c06381bca2f73ea46c183c51f0945e624e849f12c945de0e4831f0da60b641a25175867a051c0de4a5d894e136a459c147061522464488a8f11660ffc52f4891912210242008a5c912322bc1fe8890a29703e48a5517382f23f628b8d1531fbd45be02280eaa24f0cb489341418caa05028b6d0e722d345a44578403116545ae0a3909ca2d310142038a8ea2cf0b3443351658b7a44928b1c5bd0bcd41b60e6906d0db61cf43b58348a2bf457c0a68272a2c30144100515f8e6e) (ReplayFast.packedGroup 6 0x2f441098b3688ef01f419e833f08ee143449a8b57042630c223bc25d156d01f612e807d0a36146455b407d8aee47e423b8b9f00fa1fec581407d88ee47e42bb8b9f159a2cac57780b7152600ec15185af03ea01f439587290e1e1f3c8ff4b9f965648045cf8c0918520a8c05b8a99007607d45d3807c98531fec6184ba78e561c3c06d811315812e7e5cf8609174e46e419e833f053a09cc3fd8c01177a09340c38c2918692e9e01d833d067e0a8c0fa872b0e521c3c3e785d70b5a09ec059904918012e7e01d8b2b067e085c5d382a303ea1cac387920502aa40a406f8b9f021e2312902c33d067e30041394ba780762e9c8da520389f213c42b64ba7867a0cfc14b82750b7a2e9a900c247079e2c8a8ffc0db0bae0cfc16b82df139501f6151807c8ff70cf419f893488ef47e412e8ae3162248048ff407d83ea16bc05b83510102077419987230e561ca43c6870f0f9e104c20a902901b6175c2ec84470bde03d4327849b027a06fc367861f0ff61f940288769034a1b9c03e8476a4030a8c55b51ff848e2f548ff8243175147fe01b8b2b178e09740fa87290f9e2adc81fc5af207d47e619e833f22a5478e0ff821f0f6d47468ec87da98530f646144b27964e0202608c05100dd15de19e833f22a615da58cc6130bad15de8f1857716322b32593c1fb04312c6619e833f163224d45934b1996562c6401d834b010214ec0ee833d067e16bc1398275003e13f41158b0b0dda1edc2b98247164515de8f1857723a1300600a801f014915de8f1803b010214ec595833d067e0a8c13982750166007c2d684fd0b7a08ac5818b81182207c41a5808103ba1c8c3c687b7082a15cc2bb8473186a477460051e384ba0cf419f91e322a62adc1518b10a3c707bc57191e3048e2f52043c33d0afe021a8f1c08123ab14ec39290052079470639681f2a3531c8c39587250f021c048028b78972f014c5cb51998a7240f2880c06d0f92155a001c2ef0005433e56b8aad15d5417e29c855696f3014c29c8b78954300dc8f88aa0a07716ec84d424985de2dda040c249041e0202463c03b118d405e27e822a984301dc03c8b77155a2f0a5fcc29903e90786017835d20be01b2040c249041202040f08beb97d6143c2868b3697d72f4428d8b4c83c302040f0824897cf13dc2cc4b9787c60dc25a4c52516912e2607a8f79202e046a5c1c39908d919ce33985d8918f00bc552458f8a4a1a442f041e183c2163c35d86c517062cdc5f388c7172e2e24322846513452e264638b37037206b45c49198972f07845c1858f166e2f9c46391e3172e2e2431b8aa5160e2d1c1cd811511952e5e0f08b830b1e478c59883992351231e19f88c7118a0bac59848c78b1e14948f18b37172e2cbc19e833f021e433c5838b891662179c2f284f909fa1a4c1038b330032231c1158b2c97cf2d345cb8b2f067e2d5c5f389b90c22184c5a38b3105d6043c09490cf160d2f9e35d86c5041a18fa5dfc05300dd2e4601b811323112e0e0f0858f0a662e0a463c33d067e0bbc4c5897b131a0b54169839b137211944634b83a3c62efc5e88aaf0a720cfc016805303ea1cac3928701200a01bc2ac810f16e7182446282eb17352d262cc85d189fa178a2c7cb970ba22cdc5c3858f050a0a2c13f8bd917522c445cd85250d262dca2e8cb9723c60cfc2998b3b165e2e0c5988aa5005e014c5c88b570b620a3c1448b0716662d24335835d0efe1dec38187cf00de17445f0c10f23812d2619e8b48972314cc5cb8b2f17062cc45c48b07050e09145994b89a3c62cec5528053005e2d3429c81b90d8a475421e8b4706ba1ddc3c08339085244a45a14b83867a0a0c140827d16ae2c1c599869316930cc40c2818116920f6c5684b73867e17a42f284f9040e0ba4555c011003603aa299c03b220207c20f0caab0a662e5c2c781e1169a0a345c841e1972e478c5b98b3b16a62cbc2d881e096e72e5c1468299041a2e0a2c7cb37051a2e1a299caab23c614cc5df8bd1166e14e4557802d03ea1c9480285590c2608345cd45339556478c2c791ff0a662d4c562803b16e60d72299c5330b6246e40f0caa5005e14e40f0834b07862cfc5568c211659163e555858f23722d322c7c34b23c62f9c59d8b8917d6076c01d8b2b17c216bc0fa87230e561ca43be87cf0fc61764901858f0f6d2f9e5f38bf923722d4a5fccb2b0a720d2c19e833f23722d0c2d78bf9040e13dc27c827b003e03041158b07165a00e40ef8c218ae61c7c1ae4bf986960cf419f804b0032006c13d8aa509fa1f8c1158777165a077c8fc4aab95562fe25f3cbe7170d2fe655b8b9717cf0f3c5c94b97867a0cfc55fc27504e613e455cc01b040d2ade19e833f17b224d45c34aab95562f44299cb4d185a2b0429983dd15f514ce29983c317f1021e043822a8a67478c5f3805300760cfc55b81f100221c8c10387810a652ade04491e317ce014c01d820d03e22e84395870100de044c1ec80a5163e060c610453389ee14cc82183e106e12aae5cb9201155e2b141e18ab7155a2ae42b98aaa95730f0c55b92050b5a16d419f8ab907b20f7455f903b1539481601d834b240607845738720a407478c29c8ab2a4032a945cbd1e3172e2efc8ffc3cf17d52e5e5cb8b3723fb0f3c5a9503b88f2022421283b500362fbe27b8206972f14e4029802d03e2))) (q (q (ReplayFast.packedGroup 6 0x104c20a842708e60e241da873b0a72014c1b88557102a0e8c390858d1cd91cee73283cb1cbd1cd617682a90e761cd47648e0d056e38fc719919f05f6387a706c2ed1c36467c70782fb1c19331e73387d90e1e331a733c4ed0a0e019c2d784ef16d6175c304870b0f2a1c44663d029013a2212385c5af016e104c20a842708e60e241da8cc708da043c06d870b0dd20f5c5df8e64998f39e41e58e6680cf02dc1a881db0546019a5eecbdd06a216bc66389a29d9314ec8b04cc785460a8414d827704f2345c6838d0505520adc17d8cff1a02077429d80510ae642525eec9a3051e0a8c6814b23816e13c428384ed004e00540088bdd1a32314c5918d390b6a0a2c5c681f5021e045439187251b0a1e348028413084e0e242368d6f0c12302629c8558964702dc68c91df1a9a09dc15482b71a4a14ec0288201164607c25eec0b709e2141c2768027002a0d441eb8e8719c2076c8ef8f4117ba3c14604829d04ee09e47ba82a9056e0bec75a8ec90a76014403b82010e621baa604ce8703b63384033c06703e92f7605b8027002216d414581f50e461cac39287810f1a1c048028413084e0e245bc8f9e97170a2c14e8c9d197e09e417682fb1812323247bc2b704ed026e2c88a3880cf1cac38780db0136019c44243a789e213bc2768027002a004c0088c3117160e9c7e683d71b1d0e9e05b8507004e16bc1d38fc11cee076c15190670f521054395872908e61c3c3e790290bb21fbc0aa866b09663eea1d3c4ef0a0e13b4013801300220e9c7418cdd1b1a0a8c82485af016e009c009801108261054213847307120ed47cd8faf00a601e466343a78b5e02dc277850709da0f5c47b8c4f05462f746639067082a11cc1da83a71ae9419e151904897bb02dc0298d6b0712109c5ee5049a3b21e52663c2a303b616bc05b83510dce003c38487d30f2a036c2eb8413021e331a7cec5af016e076c15187b50f52043c39187290f1a1f3c20985d7198f109c304846c9863381c1eb8cf8981315cc0f8906721192e2e220840d18120e242139025198e2e2c66e8c311f99331e6c78c4f186304546184b8b816e331c08a8b8a998f02dc6188e85198e41dc86e4cc7851609dc7814c31816e16bc20987950e22036c14782a304ee38b2604cc091cc63e7466381150f692e2e66f8c810b5e076c2098b8b0f5130262148441081a20545198439020223ec08a8cdd19be320462783cb18121cac3d44c09885210dc21c86c3036e040460483b311f637dc614c115199130263c9878707c20fd41b7836d076a002c2728473082d290e3028a428ecb07d419387650e4d2bde019802d18852b36112814f060915be05d828504d22b340fa423995b208e41428adf0ade0f3457b4b238e621c922b7c33d030a15ba131c479214908e601d851b03ea1c8c1a5826315ae433c1e1823315fd0876492861a810f021c10e8238962f14642d881f504ce2b363a387228473090c571421d810e1c7c1218acd00fa2b6410e8ad7219e08e44b9c3c315fd087605a828b01020cf419f8981131e08744b94b0f8c6e41d2586c1c32261087610e851b00760d2c0ee81fd22212bbe1558ba292e346f406e41ff817607fa2b7c695066107fe2da8414810f1c7c03e808703fe2ea2131c08103ba0cf419f8981131e25cc13191e283ff2c3c01d851b170a0a2c8da40878e3e01f40d681b3010e2b8c56c8acd031200ec28d828503ea1c8c39681fe80eb02040ee833d00e907fe05a834b08ee24b42b782ef03fe2b5a2b7c33d131d07fe04081dd067a098c189897100eb07fc0fe87210dce15bc03a822a810f1c7c03e808700fa2e1c1428081067a0cfc1188b7705de25ec1558b9b048e085c5ea8aef17a112ae08a806e810f0cf42558b0d050a263c177808689570cf40d681b3053a263c4cc8313062a24b44dd818d09562c2e42a840513692ab631b85e4810f2c2c5568087162e0f0c5914aef8b56264a492c7730fcd1c7e03e8b2f15a21c7c598892518122c1c5998287016a2cdc1a58081067a0cfc5778b2d05de25bc4bd81ff042e2fac5a68aa50fc642cc3bc810f200a0bac3048558981301f4568892516662cbc19f8c091852097c18889ca98532ccc360833d0d7627b418e831f127a27ec0c182470d3d3026568807d124a2ccc597833d04622cb4177898e974f1b6430d8b9f8fce1dcc1a44b7b8db20d225bacc0108492bbe5568087167e0f0c5a9492584862b4203dc1dd00f60154007471f95a22cbc1218b3304fa0204155833d067e25ec17782311659174627785d088ef0cf419f897b12fa0c4c49242158e6a1dfa03ec07d08ee085438f8ad086370c6c4f6471f96562cdc19e833f04e6454c13a80b30b7a1c7c12691fc8e3f2d5c5a18b37160e2ccc38f8b9f048e2d4a38fc6c10d76091c34d42158ff6085411f8b02842b08f48fc87fb15de0cfc19e827509fa09cc00f822b042a1c7c2d680b30b1611dc59586c10d761a6c5d38b7716f62e7c5ba4ba7853615cc5d38671047e2b7a5d3c08103ba0cfc4ba89a11312204c0ff82d50f6e1f4c2e9471f847e2b3210ac33d067e09cc13a84fd003e08ac2d68aef08ee085411f8ae2842b08fc1a5808103ba2b7456b82150ae62a7457d87e30a761c7a5cfc039067a0a84338903f132a26843ec831323e52bbe120823f15fd15de1088adc88ef01f423b850b0a2e) (ReplayFast.packedGroup 6 0x495642f82d1109d20a692a882905ae0b74425525590ce26e4167883693cf279c4dc898505ae234a4f3c9e705ba0b4447149e793ce0b3c490525391ea0b7451252519cb6345c1e28e6c97132e2472d83d11a2d49169228a78a49f054c186524d87b23422397c72f0aad492e3ec8c84a493117c23082ea911f223c1fb88aca48f249430f5245921e112453952438b9e29ea920c061086a0e2289dd13b11f548fe36785cf0c3543ae22390eaa3031dbc3ab9180a18300ac63b47b3a1821ecc261523d8f9201b291dc63708e135466a883c31a9d48869108e5307963422910c3dd078634325c4c3cf07ae3422376c3c51ab11a8e0f286a286970d2c376456f8b6a15ba280c447171109be280826e9633142c58c423980fa08e281fc2a1207d2c5e1468b168e1b00cc3864b8d806e2e325c8c297172148762a09220899b071426651c3806e470a8ccc509233144ee2248a3a820f041c90e4af780762bda550c1eb154129760ea8a5ca1d3070c87447e383aa44ea3d4c34b0fc51dd60ed87a889871b743ba41a38986068a110c0770ae6088291cc51706b948de23c83b4a46b061407652339fb203b28a8c60522a148c62a085430d9548be290901aa45b17c4159522b82921222914c1d509ad489e14b829b190948960308384a44706bc0d4818aa44315e428e8504a43f01740de521d84060b1a6e1d21d1b860a146cf521d853a0a1c714521ba4363c0c1518dc6a4370a341458e08847308e45715219a23609e2266c495099920960e181cd03922092900c4432401485e4a3899901a623c290ac311062624c2909c25f054d48462c4809309520ed2907c5a10a09483635f83f0a417024424083b4a4131adc35f8698a40f1b7c31e520585aa0b4c48e52018dae3de28f7c4f123dd429e29790a6a3ff00dc151854ea3fb438c03551f5885246c28f9c4951129478e5198445146d23de2de88f6a3bf16f42f14971806e25c28ecc4650bcd124e249895ea3870a5c0fa4e6794a6399c53947878f0e1caa8e0c02d0e4146f6016904ba0961f2a8c4d1f703e92c8e01b8b2281b700dc06d5161805a0144898d1c300dd4446060910d807a03aa871c7030f1126f601680512311233e46789bd11a1233e2218449119d077e0ef850923e942de16c904d823641341a250b3803e039284ac5250d262f72846c29f203141de06080e4a0e70f8c1b8503d8a1240f2833c53b0aad412e2878ae6a06b074436e83490f6643020f0c05101620782817c03303e14066287904a9f7716f47d7c0c104f10dc602c853f06e1153e2d7854f20513e9653b8a5507fa29ea72fc1cb0dae133485b861e9497112452544c7808603aa260c4c1098e397c7ceca5114e6100444b4e5f9cbe0ff4733c3ff1131397e2638a530812223270fc52721bd3836186833099e316f413c4cef96c61a6a669c90d120a0ff44874cc7818203aa2a7c54f0bb12f762de85e88b3f02a42cf4b97a0e6035a3cfc79f0ef10d0e36d834296d7470c03949bd888e26f25a8c0c308412c8e15181f4902b15f41d7449392ca124c4ae47f98cce054c18547f58da6193c88647f380c6438a3f7cfe104ed1fae2858b6a8f271c3c3c980db088e104a3afc75f05ed1f663ec828d051e31523eccc5b054631c23a6c74d01b919e60ed86788e9b10543c687088e77184422547358c021412390c50f03e11c3614e815f12e11c2e2be83b28cf31cb43d4460b854607ca275c58907690d7e2849199222e07c2033c041008e01141ad852b0a4e0d7c2908066874f04ac09181bc874b12b40a484b485f712b425a807b82921232033c4ef09da009c00a801300220e9c033807b05f633ec6718cfd0b5e40d439187810f1a0e941de8cf0874b0ed41d9847307c2103c0888427071233ba17dc4ef0a0e13b41a883d71c1636942d781db05f637cc81785390f021edc08883a507c20ecc6fc42fb8b5e0e2421381f1077e1c8c6fc878d076a11cc207407b89e213bc1a88c6918aa31ac61c85af00f64374391872920121e343e787eb18be0bec62d81ff08e60ed41e58c6285f709e417682fb233e316203dc1db09e2141c146829f0532316c62f8c5d04ee09e415b82ed05f6315c62c853b0ae640648cf406789de141c2768027002a004c0088b2300ce01ec23acc3b033b0f5c641407b8b5e02dc1a881db054601ec628819d08261054213847307120ed46228c470a7215c423a84eb189a1f3c38685d920520e8e335815509650676151819c80f70a8c03d819da3821e5203dc07b0b5e02dc20a8473076a0efc665407b854616bc05b8f9d21ba1c8c39587290f1a1c3c3e78415205217645b587ef08e6055433584b319a5019e2d780b709e213bc2838bdd00ce01ec15181f50e461cac394878d0e1e1f3c20984150ff240a406d85d90bae109c239815502c2043c335860908da0ed42598fbd07963e9203dc4ef0a0e13b41eb807a822314e4029837080f716bc05b835116aa2d44717828f0746099c13487210fb217645b585d70d9e1944304860b0e161e54388902901b6057c0ae815702c2044433c87f30fea1d5c0d2819d00f6184c15a47218b5e02dc3c3879308261054213847307120ed47328e6d0b1b14e45cb43a38b5e02dc3a687470e1e1e4c3e987f90bae1824385406789da141c03385af016e13c42778351198e0a8414d827704f21cd43c487950f96)) (q (ReplayFast.packedGroup 6 0x6543aa419b8ede1dac3ab875d03360aca99fc20d0591037e0eb846301b31b8c26e400581be001406c46f383b6014437981eca66f149c2cc435586aa4cda99ec02b06b947fe28c91fea07f144481f454b8b06152a989c51b26254c062c59300a5db071c97652cb8daa4b2a93cc65b24f149fe16b927e9eb318147ac5239805e48e299dc02d03e5499628a902ea1cb196c872516b8c0a4992196c32d22d52e2e0198b8a8f2702dc3c942578676095a99cc3d7077a350299bc5490a0935de6bb83cf07ae0ef46ae5335a6624cce1e783d71a794cc678d83d11a954cbe1de8f12a55f292c9578a74a65b28dc51d844314653df62c083ae9aef35dc1df83d11ef935de6b283b91aed15062a085a4a6570dd48a85275a4ea29ca994c499093e29b2993c3d11a0d4c961dc8d0ca63f4c7c683527da4fa1c2c00f909b219149d693a890ea647090434d454b8a961692990c3d7077a35c298fce43078a391298ed0c90e154c6e37781eca63301440298e12a62f14ec81e53158a1e3f32989c5130a1a3a0a988c50f0a2a146c7c645d98b621762987c43f08d54c362d785d8a61711c42338101087d237616a88dca613367c0898e388deb00b437a81f4a0ab0f9482a52e381f604d22e2c5c525c54c1e01b8c60a60b14540fa53038f824662980c51320c14bfe22d905893930b5c4e452fd9a960efc794461d8db218741a452c5818e1082902c8fb258a28ea4c3d205130e0b7c47052fb8db60d2297cc1151b994abe5348445122149be29d91e69497292c957890c930f48144f249258a9249ba3b1c32f20711d660d781b7012a03ea3aac75524591b1e36486c70b0608ac96a808b03790cde19b85f105a2097c3df87590ec61fa6916819b83360bda065c98701961fa41ef83db1ef91876492861ca09b249491f488191020c8c427405980b208024f8c31f13e11d7e223904c8eab1d7c3aa52f786ea10fa4a7c3170632253a97ac7110f951c76191871c82d7034c0b552f38946126453847f78d9e1fda95cd2a72572179a978c5cf0d9e073416d919725df24947bc52ed839206fc41d52eb8af216624e9c9a105a2274a765cdcd1d960a2c71952e9828e0ca418449f1863227c2973c5970a094b96201887ca28b116c8a252d9a5b223b2971c0cd084949562528698906f495441b887f05ba20aa41bc2d905b620da92ac9b9109e0b7c4135167a2ce495443f5167a2ce0b6c16a884aa2cf459c4dc4ef79dee1372970c5cf11392116422831f064220e2422c845063a217296fc1a709b54b760ea84dca27744ec51b52db86f201928edc01123b54b6616e8996a5af06a416352898d7e1b0c94449eb862e27aa936c6c90d8e031493652d5811e4b0a969c6d906894b4606180e6a59f10b41cc52cd9b4a0a3c717494b8b7a09da4a0c941133a27c418b894aa5971b5c36c8a1ea5930a346e44f87805a1bd40f64ea980a601447544dff9bfe39da772cf87051a3b92963c323144d4b162238a32a587160c1155253a4a62672960c54907054ae627692b8a57f0a1c76b52bd9e2237341478ecaa50b22e419188f891ff4a1448948fd91fa23fa955c10704dd250e188831d063e250a826c0f52099232e16f82db119544be0fc853093af0b6c4eb416b863a4aac897816aa577147494f52b989de16920b1c1c3063a4aac897816292d70c7418f896a9283250449983131325250618e831112814ac636486bf0d8e1adc95852b7810a020c0de52b584be452a959c399073e116c1c5514f88b6453a958d0a3040d4abe221890a8e3b193c24d813d0e394ab60d482c48f371e6c3b8493781a624da955c1c3063a0d12954c7f9095d4a9e27c84fd0b49423e069831d037e423c1a252598352136a847c76f0ee21c5438d92588e3b059c38e908ea54b0b644dc52a3835210ea8bbc6bf0d8609b495182c8843b0b7c8bb85cf04394a8e0d7830ca54307940f482c2a4b3496408d529f8a8215b294ec02d0dea4702907c5a3241d3d66085929d14851bb67ac86ed1e9541360e4904ca53b1714164504d81a60c74826529b807a039a94cc35906aa10da94bc1e906b217142825295809a01b2949c2a11cf518862dd85e68c3b1884353861ca52305240c5528f815e06f2946c1c510754a2e84d848ca51312340d7843ea50b173c46647d78fc21f5c2e79284a50f1d5c15947fd8d9e45dc18f85cf0ff925c605b8970a1cb12a4872528382160b22940c96101a626da93dc6b70d864a0290dd21b24f64a0c742524b80a646ac871d0e300d91f663ec924aa50b19d4355861aa5070a3c1518e2ca503117c31e47138e26047293fc0f324591bae37486eaa4fb122c242814d213510ae2f7842aa4f7486c6d15279894a122a93bd0c507310ad63ab82b4a4eb1114533523d80a648f482f527385fe06f2938c5f105ae187a5b5c02d16d549be1ba85a4a4db03240de47fd8ffa1db27f6cfed1a9634f41e18d409993337466483cb189d49ae0a9814b084949a60169267a382014c37a526582160b1a931c02d00663142930c6bf0d6e497e196869e8e731ce43934ef7835210f2747c1a909b936ce6d9828b1d1d37fe6ff828b1ded49760e183210fa13f067e08d8107ba3e0a3d3c7a70ed9496e634828b1935321e1458c868fb307ac3ec8c6b0516327264ccc670516326292cc19b02cd495e1468d36935b26b442d83ff1381) (ReplayFast.packedGroup 6 0xadc5b7478ba20614bc2938b550a0e0e345638bed005a3eb457387888ef7006c073473b897a0e345638bed005a492a205c40b0b561dec20585ab0a4e2c042978b550e761e2c5f68fad0f121cb41ea8adb184d1e2e293840b0b562c042978b550e7612f425c838d183618441ea8c2715b61cac3d1844a88171cec293852f0a0e1f4c20583d707a62b4c5658af9053e0a8c5708185159d102e25f84b916aa2c041ea8c2715b61cac3c5852908152b6e846901917760a8c0c28b248fa71dec27783d707a60ef457c8aed06c6004c033923715e11dee2938b0107aa0efc6138bff0ef60d8a39dc5270a5e1cec5aa83d715a51cee29384f10a0e1cec58085ab0fa600540228067159e2a7c57882a321364cec39187250f0240147d6855d15d218442168af48fa72c042d587d306c62b2e54f802d260a1c8c3928781200a3eb42ae8ae90c220e3457a47d385462b3c14680ed01822b6a39dc52707ae0f541df8c2717fe1dec39d901905460a345928fff17291cee1eb852707aa309c1df8bff0e761dee29384ef0026019c91b8c0e8e770d8c29387230f023eb45f6872b0f4612f425c838d0e76306a294c0b1158d098e01f852104c62bf4290852707ae30ba131c03f0a5e14845a78527185e13bc208826302aa0f4c1de8c2317f62dc40c1818718162c845db867123fd098e01f80410a42149c61780a501120ef45fd403f89de10441318c030a522f5c1eb83bd15ca2f140448b7117921dec3ca878d0e5a1f4c565803f17a6148c59c877521e62c4a01fc41104c6300c2948bd707ae2b9427783bd178a2dc45e480890ef61e343e98acb0aaa14c401f80a48a5313c428e852917a62ce41238ae5077e2f141228bab211a1c8c39587810f463eb460b8bc117962d645e48529167214745e98bab211a2c743914c17897a12e439d4c1387a62f5a603c3d3179d300e1318bcf07a62f5c1ea834a97e31e1c7d64b05848e2f5a1a5c24715c9098e2088b0504c60d2c1e6879e963b1e34207479f879e309a1a5c5070a520f345a5803b06961e7c58e8c168f3f12f425c86110f3e0d7258ec50700762ca460384f1236e2c7415191b4869700ec5f28fad0f020d2a5edc2a32675098e1e8826296b311e4216841e84c7098c208850716b22ca401783cf154e14a45634b5984c62d642778bdb0a522d145b883b916812f6e5828555225d1e7e3cf844a96b32b4c29483cf1601098e5828555082213c4277850703d600ec2988b2907a20ee45ac829f0546098c5d6c24d175a2dc45d74b598a0e46e2582c41116b21474582426395e22b3c1318aec960b2c141e78ac6960b0f3c283802f16522c125accac316b20f346114b598a0e00bc5948c0b072a11e41dc8bfa872b12fc25d84bd097228d45278a6314da0dd42298394960b0f341e883b916092ca61ae9041081d2c162778b050a3a2bf46118bfb16e2302a582cc2716022ffc5b88c0e881f12ec25e85af081d2b2e0c18187162640fc5d5477b8b5e12ec25e8417016e41445894411a72e2ca425d84bd15962f6c01c83d1079a0f3c1dc8b05185630dc601857d16e2304c05b84110de21dec1ae851b04962d62565d39716522fc42908acb0e8a2c149d28c1316c24e7c60f4bf197e20d842938c3707ae440c5824bf1959630cc9cb8b29274e304c9cf8c1f071a4e745f88789271e014c381900d00822c140589390a71f14bc9c78b58a73f12f425c8115089a4e7c3c6879ca74f4e9c2778527186e0f5c1e983bd160a30ac5b88c02a74f4e947ea8b04a74b0f5c1df83d5186e300c615857d246e004c80653a38afa48da9d0c08301120fc27d6c4bf097a3eb29cfc4bb097a02dc208539d897a0e3456591ab17e14e6e3c091aaa73312ec25c8a6ca72f4e5c9cc8c02a72f4e5c5ed83bd27354e669ce939916094e769cb8bdb07ae4e6a9ccd39717b602249cc818318560f4c9cdce1f186d4e669cb8bdb008a02929cbc3d1160a0f3c1238c3680ff402403f8223027e1b9a034ca05068e072403453958b6a099a9c9c6170ab94e46014806ca71f1e2439691c0a71b19c428885929357102420089aaa7170d341f853898bba177c9075387867e17ec36544eb812613aa9bfc06326fd4e160eb84d6a7071adc1f94fdb9fb6081a9bdd37b05460a346e053819a260a34699537f8aa20e1a9bec60108794dee6cd828f1c4d4de688d8274a6ef28f44d185cf1475469628c91a4a6eb17f436585c1087d4dce2dc85b70d954bbe0e686d925de0d229b8c52d0bd1411e32e830c8ccb40cc3328589061502a60549046a6df14742b6536d8bee17d4282536b8d364b9e2ca92e6a6d303fc0eb85fb21860b9c0988fbb2309187e2f784470c3d4d9e17390eea6cb17e4803c375200e4d8e0db83f2885703d4223842aa403114c2b2c3750739157e2af8564973f1b5c16d8b9f240115962b29056a6c3338c1478d02a6bf00841da441da602164a039c41d091901c6039800100e14d76371845f09a94d6e2909002876f15f41db52c187064b049acc54d0d954d5e918856c93eb46544fa5355a102062a9a9c52720054d462979002a69f1b8c23184d8a69b0b8c7f9534b86320c7c4f64a05839a0d1a4faca05062227d29a4c0ff0259407e01b81f5203e03529a3c21702594d162dd841ea68713e42b653418a8a15b2923d24706911d560228362832f16141d74195832e)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc637883cd07a60f5437a88c916091bd65728b01072643b2378c03f16c200045e783cf07a2309c1238af8889f12f425c839514c9104686d8afc881f101c5414395872a118422f8441056e1abc0cc86a9097a29a450680e712150db625e84b9097e296422f8a2a81cf0b7c923400181ce000425f84bd149900062278411007e0adc37a84790f162d8439a83a1097e12f41d4800117922aec5f1802f00a60dbc3c4872d079e0f446078af104962eb41b98b448003104415b844f0dea11e439a803f0f162d841b680010f0a1bc4207436d97821c5c55a4001897e12f41b6836f09be00040298b2915611e2e605873517d212fc25e8ac300a6103c8f4836e8e6b0e341c88ac317a6302c38bc02f0a2e2ca237ac0e70695113e0738395897a28ca1abc4bb1469047694f856d0a8a0fca08dc2d72062278a073c395089e0adc208847908fe120408d85170f160eac3d2845309a2133c22b8455094e039c60587c7056e302c54c8357007e12dc37a811d021206f41f383e9087e4dd439a411d8822145c0138b2881cf0d5c01f8411096e1f54073802726ae145c5948a9681cf1bd408e810901ce10fc06085450e2d1f561ad803f096e0f3c1e8935715262a6c12580868f8f2c8401c8b288f4b12e43c7ca73080e225a3c5c03f089e046c25f84b920860f3c1e88b010b32129452847178b8e141237ac0170046039a271c0132165046e23c84e3023504762a185fd0a09046e25c811b08b228da08dc4bf0972294422082b7007e10440cc81a10d5229d43c1845b06ea243452189dd12ee1fc493882d703fa1f943ef87170ea6046c08e922d051e1e2c7ea90a716c22d3c57e851901621bd23c5c4bd17922f0420791e90df91e0e25c8a3689c711fc15b803f096e114c267845506c22f4c54a9356889f0adc01f84f70afa0e5423c83a9089e0f3c2718565897e12e452844e388a611541b0856d17a5113e15b803f082230bc6078b6117ae145c227439589764e642298a34856f12ec25b84b9056e16ac1e784e3072a15943c18a95077a0f5c5e28ae50f1610cc3c785850b021b2c26787a506ea0ea452247a5897e12e452d478f886a2a5425b84b9208640cc1f38375090206f42688a488f1712f45334783872a138c01f838d06c115961ca84e3056e00fc2b2838d07a60f5c80d8af88acb0adc1e78bcf07a60ada1cac2b7079e0e5460382b7072a00fc294c3d307ae40340208af8872b104415b83cf007e0e545e083d70a510e5615b83bd08220f3c01f8fad0f0a1bc41eb83950a52103c5e443958aaa14a41ca8bc48a53437c7ea90a70a51138e15b85ab09c61044308850b182e1e843e3855c89c70adc1e7803f17960f5c7ea8af4869712ec25e8a62856f1044285803f056e0d2c2718565201a429c89f8e1f004e2b4c57a8acf153e0a8c30881150faa01bc00591be8e771b8c26a4565856e429c15b834b1c3e0adc1a584e30aca1044876873b01622af45518aa7182e1dd439687a48e7712f439d837511251cee25f888c8c170c84887456589c6155401f839d06c114a65678a9f15d22b4c5f88bda89c700fc2088529201a004c0138041008a011c876838d09c6103c2b28fad0f121c0c396860b0eea2b3c5b68aa28c172b4c5a28b4b077e4e8c5a0456597ca2ba45f183bf27462f7a271c7950f1e1cb43c18fad09c62c545ed8b3c8a5300fc806841100820114023852907aa2b4c54f8bdb0e4643b43c0838d1f5a2ba2294c3d5159d138e1b0838d1569105e1ea8b0086970adc01f8411097a12e486f8b250696306c308844b0f4a1cb480690a7004e182c5aa434ba14e0d847ea8b550e7614a458042b7856e0d2c208850b082e113e594802f158d105e20b83b917fd105e1e68c0f0aaa0e54613434b88220f441e6824707720d2c2858af9089e2bc4594803b082d113e2aa839588f20e5220bc241048e2b4a205c6e10d390d2e12383d115d90ade5eb82b7048e2b94208834b17823eb43c4872d0482091459c8bab00660dca1a5c247082215541cf8ae5156200a405884bb097a090459c91c106960efc1ea8bc9178a2f3c2168479113d0ade5eb824117ae2ce455891c1167200b4208850b0e461cac39287810e0240147d68bc1056e2f2c1a58bc9085a1fcc5b2853b00a2155c203806c86971cac38087230f1a12ec25e85af082e002c03680b106950ade39290050e561e8c208850b097a12e4308844f0ab2046429d8b9d041a2d92131c6e109a900fe01f852f09de141c20884b904c6102c15b8565077a1e2c2718b412066090c59a8671150a129c2548a76950b0ef45a08a5f8112010405244e38a0e14bc20582b70f16470415b85ab077a102c02085070e461c9c39287810f1a41148028fad0aba155c30884e314be2f7c3e98bf694bf13bc0448b71014a061c9c6840f175d1e2e2d583d3169647043938725208a40142ab84e304864e345d94565807e1044131878b04c610443088441007e0adc2d5840b0a4213b425f84bd0972297c5248a830aca296a52fc04122060e7452f927b01b21b8c0d581d50c7a02948ed85f90112475a52fc4bf097a297c9008a848f17102c3c582b68fa70e341b1478b8f163eb43c093028f172af455a838d22050ade297852716aa102c2788507056e1e2c60d42b78c22305c3d287a10e5a1f1c5918b25158e00b48fd8bf90ab22e545d2853b0bd6) (ReplayFast.packedGroup 6 0x1d4c3ae87e8823705240ea84a7031900fe61e8c53051a30ea000c7a5007e12f425d811b097e000452b8453145900061a987a5007e046c00081690dc2196c26d81a7091216ec1b6879f24fa114c15b436d8b7614ac806878b002a114c84d416986a60db43d2803f0236000425f84bd02d21e2c5a4879e86db00fc3d2811b08aa0db21a9c03f0f4a046c25f84bd02d20d4c22a8a2a86a700043d284a50bc90ade08d8a4882d3114c526403f8f4a000401f871702d2066648a852b09ae13540d386e316be1e0a0b4c11b097e12f45268001007e14ac3d28717201a004c08d816909ba14a435a86b309fa16ec1d9890a82d300fc000852b0f4a1c5c806801700261e2c5b1848f21b2105c48a83530236172435684bf096e067c0cc86a9034e06a40d681d709a60dec0b482b708221c2c24685bb0b1e14142fc85790d9505a645d882f11de2424190809d02d11c5e25d84bf0236293a1acc5bb210d00fe08d84bf0976293c08d8001097e00fc28f839f145100fe3d28001007e13e429481a9023612fc38b837b145100fe08d84bf097a00fc1ac8a4c882f129c9144359800216dc2dd85b909fa1e9448a811b0fe210ec0d7848d20862d2420b403f823612fc40b84bd097e000408d87a50f0a0d6448a8411007e141248ac6e1094a135201fc4bd097e000408d87a50f0a14a40d684b70bc21b8c26a8479007e15e436585f914991e1629481a70d5e17843f88a4c8f07122435984d48d5f1294077452989ba135c06c868b0bc1105e20b8a8317ad05460a889e2882f0f5c1e78ae4856f0adc549439582020d5e0e9812e856f0adc1eb8a9f022a2bd215bcc1b022a2b1a0b4c1690ced046e08d8aa3056e0d5c39a878286af2a8c1ca411b80020adc3178aa302361a2c372434b88e211ac1ba87848237046c15b800122920d2c3cf85250d122aa21a5c2b7023645241a580010a56436c29485e10d12105a08dc2b702361b8454c8356897340c4207c5c52049046e25c84bb056e0d5c2078a45097612e425e8a7f05961adc35a8375228a1e1448a85c50235103e1ab82b70002172435784bb03321aa425e84b9081e29fc52287350882186c3f387730692286a207c357056e1b8454c4357856e0d5c25d84bd097229fc3718a8086af0d5c15b86b7000212ec25c8a890c5e4d945224357856e12ec37183570e6a291a1abc2b70dc612ec2298a468697103c1ab834a954f19dc88492d286af0adc20780010b761adc35a878506ea0d5a207c0010b760adc35986b5097a12e42078489035e2a8c553843b14c92a9e15b86b30d6e00042dd840f091206c41f984fd0aca1e7c3448a6295470adc000860b8dc61b842f24565871a1e2a207c4bd0972159420782b700021a2c37185e48acb0adc000868b091e16ec27884f90d6e1ad435681990f0a0dd43c587830dc6129c2b68a3912a228f44fe85650c151e163c283f2950b034c4da42b789720adc3c747c784621fe215bc7170f8e114c54d82b68f8f13740d481ab21164b7415b8aa3091e12ec4a88a3513fa12943e38a3c856f2a8c25d84b7154e13740d481ab035a225454282b708f22214558c37510352a9e22988849547135438b8453110a1c5c26a84531537101c51c4a99800218242f24a978b7216ec9154a9380022c941eb83cf159e2d8c5894417882e309a543c331096a461a0a9c1530cce0c220b5c2d902d52a0e1e88b0094b313d428185e08f3f29643cf4a638a4a16623cfc79f179d29661e68c128f1714ac1b04565879e16ac5e942b780021494295803f94b22ffc1dc8bd68003298c2b28001056e13740d681ab03521e2c38b803f096e2a0c542c805100613ec54286c3241e106421d4a8588221b2c1f885fd07521412541c56500020adc3c584d5094a123c96e840712c2284c53d87c7833e1aa43e34a638aca1e2c00082b709aa129424792dd097e067c3548a0714aa255c3e3888c856f12fc15b8a5314b7101c4464a59877a0f3c5e24a49897e28a24bbc1a909ad0ade0008717056e1cd635b86b5200d0ade01f80010f161c5c35a929909f61594371856d056d13ee27c84fb06fe25da15bc03f0aca1b8439a8aa9056e30bc04dc09b14791cd601f82b70e2e1adc2b286e307da0dd41bf83610ada1cd238bc4bd0e2d20662038a868acb15943c184bd0972292440c8565000212f425c8a58903315943c58001007e12f425c8359103215943c184bd0972292240cca65083220644bb4a5990362992524c37514c9103e20788a093c705340124977a41e0fb41f983a9036e4df4282490ba31e10ea44fc1b107ce123240dc439086e06dc36183f28fe303642fc92a28fcb442c1a247d5a6be14123c5c34b00024e641ab84bf09761e2c1ba8a4e8f1712fc25d878b035206ac21e86c307e6293a3c5c4dd0d6a1adc21e93630f151f1e190809d16191e2e25f84bb149d1e160db843e8de306c4246444f87da0fbc35f914281cf054c87c4001807e0004073844f0f0612fc25d84b914a22064536881b06ea1bc49448419241d0e5625e84b914c9039e07383948deb1b8437a473597f60ee45e947179126101c53346f5894a4b7c93c46f187da0fc4216837f03621234208c65f0cc61412073c45508ae114c22082b714761abc0cc86a911f6039c4fe400180020adc3788c2308220f345e944118de20adc01f841100020adc37883d51845)) (q (ReplayFast.packedGroup 6 0x100c4a0426984d201d4187824d00160cf45b1869115e63064262824f069a12ea262c24d214e002a25fc075083a2c6c14387fb171d09a603a841d16360c3c126800b067a06b40d98b6315e606240af80b59252250c4a7893880eb107458d833d067e307415084c5168e00dc28c84d303ea1c8c394872d0f9e09a460c8671207e2654409898912ea30145958b8f016a16c4177807484d3107458d8c1d0542134c13484be89a70c3c126800b0d821aec34d85271faa1b0418786bb0d3619ac2628b47083a2c6c60e82a1049a002c19e81ad03662bcc0c4815f124e47fc6028b2b171e2da41778b7c898b307418786c10d764c8c20e8b1b054208fc25fc41d16360c3c19e81ad03664714579441d849a002c20e8b470a5e437a25dc3cb17e912de29d9140883b093400590d9083901d603a8b7c883b307419e833f22a62e3c142830f049a002c36086bb1c3e306434d867113750c9e8e987da84d3093489f800a849b0f3c60c8241079e3064122824d168e10745c7803b0a360f3c60c8bb1064e12ec25b828503ea1c8c3a3900900ee0bbc111856f20fa139c6028bf504d216ec23c80b308490c9e1938b47083a2e3c5d883cf18320934292803b0a362bcc11d8b7d05de15bc60284bd8b7617a2193cb47083a2e3c5d88285049a00ec28d83cf18320d6c335869109762bcc043823b03ea2df439482ef0ece15bc1938c0502aa030c7e944bb87b63052126cc1d07a2093225bc23316f909365a383cf18322bcc25b824d176112de1e78c1904762df420e8b8f0b620a3401d851b06e60bbc39187290ade40243e78c0520fa2fd42be8b710ce6305220ec35b07a201f21bdc4c126e50db6262911e86a713c42cc43378b5e02dc45b43339fb203ac076812121a90bd605b870d053a13843a642f3835a06e409742f18da604f424d8b0c855f1aac17b42ad89da13e42f440f7863203da133c5fb0c8909461288d91079e359a132c5c5148509861ea83d31ac9096605d939484a70efc1e88e5284a30f441eb8f90849315f41da42398ac2159c282422184722b4210fc21f1a7a0ee46a0421f87a20efc7894201879e0cda0fec1eb26f63ba41458dee83db144c28685171f99057601981f50e0a027a0abc3d7079e357a09fd3211b060efc7d440d589fe13d42cc40b989ee13bc2b6407f85b60c7c2e782a680d317ec16240578d7e0c2202ad12b0311002e1a98b370102077454a833d06660cfc1bd800b00aa2ea4142896f12f6262c40682ab055e0ab40fe8b9b042e2fac557884d132607bc01681cd014e4bec2cd906d0db61c8c3b8876b034a1eec2ba807e80ab002c1a98b37045e090c1228b7715c62f54006d19f20121c8c932400b86f60d4c59b833d001a2b8c019800b05160a341428b1117b22ea41228bd500ae0cc434a805480af09145ea818500ab0f7c5e6400d8462090c124400b86f60cf400582ef16ee0d34119823117862f541e58ae28017003419f833301022a541a98b3706f6002c5cd81dd175208bc121824516ee2b8c5ea82f51842437483487230e56094c3808055055e07f4373880f042e2f4455788110b522224034405586a62cdc1218ae31842020419f880b06d9003619f833301022a541a98b3706f6002c5cd805503ba0034130826512da015c5d4822f048609145bb8ae317aa087c28a90dd0e461edc29d821717a1015e1bd80bb178e0cfc130897d0d820cf435d830f05de0c5423b8b7713120d3411990e523361a6a005c2ab03da25b44be87230e961d1c4258985039a029c2cd86db00ae099c005813f017208040d286f70a7a1dc43df82f11409015e05381cd09ca194c2d982010d621eec3df805702b901561bd8353166e02040ee8a9506660cfc5888087016a308406a8bd902ae2e6c155919312da25f440587230dce1d1c02b80551096261413381cd0b361b6c32985b30f761ac43df815d8ed61d0437b8a0505e609620abc37b16220d4c59b84b702ae18d45c68bd082af0dec58880b506a6021c59b81b9035a0cfc175934717d6407c0af8161175241d45e640d586f62c4405a8353010e2cdc54a8081067a0ccc2e485190b621dd4391872b0e521c9c80487470e1e1f3c822826705560abc1568b9b096e03540aa815f02ba055c5d4822f048a0cc45bb8bd50cd60bd42b98221083a174c12982510daa1ef225bc353166e020419f810f05d6085c304926f17a10dee1a98b37067a0cfc5c38ab7161201f48a98275178e00cc58885ad0f6a0a8c0878b7323490db63798aae86a70d4c5c3808104222e6c155833d067e08f41b68ba904fa25ea1a9c35304222e6a1b6c23d045a09261248ba886a7020419e833f161201f43fd91f9178e30845ec8b1106a202dc018829b155e0774028811323210cde1e883cd1b110ade0e481cd10650ac629d82ab0ab21f043a587470402002c13342a5808e4d420d0c4292355067e28c91d12619066e36982db0fa21dbc3eb876c832b149c55441698a1e470488b8c0881ef0b4412f85f10ca21b3c2e781690e9e1f7c3f69213054a186433a850901ee1d8417b819f066e169c29a803723ee07c207bc5cf0ca21b3c12f82d102d21fb433a8677091e17c43ef86190a121d3c909923f08820a9401b819b032a1f443ab82b124fe48b429d81a101ee0cdc2d382b714224e1447a42b78942035c97a8556832b0b4412f819482d3) (ReplayFast.packedGroup 6 0x1bf22ecc519051a176259cc05109552cde4af895b0886258a59ac95f12c2102441f4b2989fa44d2592c3ff140d2c060e48b008e33074422185ef0e312c8e2218a7c94a310045284ad580a62b52590c4250b76195c34e4b1d84f20b2258dc36306c20044276838696334b3415192c8962b33ec1518d1696271b4c251809d02d52c468b180c11ff209a40754ad58852045405b844d0f3a1e043c691ea866f0a6c0898336820b2b540828438961b34146a6828d1a552c261518dbc960b470401687230e561c943a587010ab3401476482a90ab12c0607a90b695fb35340588cac95f315d417545598ab22f840374af581f604ba579c51f0bd12bc6030921e95db47741da85850d3d2ba60e990a903112b9e13c8fde95cb13048514ae39ca20a3c71240ad815a0092570c0a30142042256dc52100820e3c8014ad5886e45442fe8276864f146414c832716312b4e36186b70c7d2b3e14881ee8abb0cbc0c8455b808a46ba26fc55d09be156a255c02b09552b2e2a493588e330b6c82691968dcf1c643734ac78e324b9a11cc71904712b0e38c936a8fab1c643ea44118e32104227dc71909f5054638c815080ab1c6402a4abd8e3244aa2afc7190abd2aee38c936c956f1c6487d4ab58e324e22557c71925c51d6638c875895471c648964a9f8e32483a54cc71924392a5638c91068d471c643514a938e32419209bc719026d064e38c819295131c6482b42f98e320be207dc71901f5042638c8108804b1c6401245058e32141233dc32124ba442433d42af8ede1dac3ab875d055d233e46789b89507339c1518d2895034d8468c49278b62249a011c023002e03aa53fc0ef066106d60d981b494af07341a447bd861e1ef2527c08106f5104e0318412948f11649b2475f8db21d7a281c503148d09be281826e883b118420e4a4d8a1e470a15bc1d1056d0536231936880e7053403945a98b4216a2524c50f17151d7e16f875e82d707240b54a478bfe4aaa10ec6d30439291616c908e84df17fc137481f815a4b6a15ac2b50edd200e4018407103d28b637091129457136c0d482c894370a146d541a5800206922dac6e309b5000e2da80030add28162ba846a93c736941408e2e932b15d4236467d9ede392c1468edc8567196c34e42af855e0aca33dc67d0d4a19ea4c5c6250c5e1b2a4c2c18312df0224879496d8a76143c2ac494f8d861adc31e4943807202dc5cb835c9273090c0c64929845e0c32493c28d234907160e281c3038221ea485c48d090e196c25a490992120c7c18e8964921326ec190892c85eb057c17a48f98a3a16623dcc6bf0d3919362fd82c68c97193432587b88c3717c416a861a91eb3fd46a348e78d7a1a72471c485034e1bae35984da899b1bac0374495862e125426644c3863e0b6c2614761a50e1d82178c32105e122ee17484c49113075c44448b7878a3d6a444c6e109b91d2635a8e8e836b06d436547318bf60b0a12cc2ab04b21d2439880588ae3051c18241db83b614542b8917d03e91fb614f829d1c05191e3238f148fd31fb43f4484da2f621347bb83cb1abd21361e183dd1ae1208e1038218902f1af435986408a67145c29940598a7e0162409c63f09cf1af434d44d389ce134a408ce811c560a0c71d480fa702362a402c10108711ec60eb934e8f5f06bc0d4818c8f5b075c26d4719900a101c41146d7853e38a2266c13b038a1b5c22184cd0f621eb43d787e10eba1c643e6816705020a3c7bc480da2061d540c5480b83a645d23f8d22124a11fb619080b48fd302d44a18ad48fbf074c94847d79cba3c7414b8dee8fa3379c72782a31ee91ef63de829f09a51ef63de8da7051236523dec287054238c23d2c68f0d0a1b2a3cfc32921a51e26248849f12b91e161ee83c517f907f69bd81fc8f0715e42bd86ca8edb0f341ea8d5e8ea74adc947474f8a3614ca3a6c29905223da23a3c2bd24e51d0635985c68e4f1b7c3224717830648a2389c7131cb60ee47364713879e0ef47294711819a4092386ca79121e111c53346ad8dc64b72354c6a90d5a0b4c167899c8e0b0a5c8dd4673820a19ca37bc6c30d6e19122d4c0ab0b511bce98893131cb6142472c46e78bba177c28246b19cee184c73d431991f20c6447346ad91a60b3447a46a9930a238c16c89ce8cef40148334675879e0ef47bd46738bf210ea329cda3050e38b2302c1d709b9174e1e88d488b6738f43088e408b5b028427145a9875a0fc22d3c69114c5163e22380f50e2610aa033c36300ce0d82158c5b105060ac22bac605250507f60fe8e5c8a7b11e42e245358632097c8ab917f229514a608c8bbe89d301448d144138aa2083481882068673161423f83b481af0d341178308813311fc0cb406b890205c4257403188e613aa007c115016e0d4401880530852104c27484e506721e243888703001e035c04c806a8827045405b803100a610a420985290f2914be29585e88a531c4438180d7013a01aa286c781022113fe23c842489cf0a3414f82a31b7d134e269828b053a3b8a269cde9050a372a262c465026510760eb80ff05c604d2134c5fb26cd093627784fd0bd101d603a8bb104d2093403a8245176109a61218af2849b0f5c60c4075849a002c0d681b3061e107458d8075097e09a40af8b6315e512fe5b1818884d312fc19e86bb035a09a426c89310977))) (q (q (ReplayFast.packedGroup 6 0xcfc3a342f5806e0bd25cfc1d1173d45e60e99354954707a45514f85a2f2463c4af45d38ba63c626c1c29d053e37620abc1571f0a0f446c14c1f879e0ee4794414b8296307a7c0d1a12321288e6d7828b1d1925a67c283d31f0124c64b48a23063e0c8449851b1853e0a2471551a5858a4a8417c51a390062a547d650d5a1aa079416048d587aa0f346a743bb877623524a6d2c7129946861e683d31e35288e4cd8323129125a64b48a23063a270a883c909154f285c19189468d9f1b3c5534fd9a13e123255bd2a1156d383616e8a14967b0b6c16c891092070b6448149d79fb20b344eb4991a20e26441ea8d3c846b08d470649879c721d3c78a42d7930e0b5a470cb3d2342234416688e0a3430b4c16c898291b7469c16682d911b53c9e1e18f26a3273c3c1e78f06983f200c60f830aa3233ce41e78f169ba303240de49ef9e2a0d946e84991a20e3c5a49fc93f1322266c18b89ee9323485418e8990927f252490a893ea31f128c53b47e583861f928bfc1c9063e1f9636987e49b87370c8becde11c920a2c76d4d7f94ee27dc18a8a108edb1db46bf83d11f01307e1138c1f06113d3e7a78cb88213042421d511d811e08aa83ec109085a01927a7cf6b1c9605a47a748d5a23a235483e517b8bf21c9a1b6c36d0d9545d60e4819b863e066a8b9d26d04e5452655d908d0cfe1b2a8a2c2fd04e9450e04883b0a2831e6c1a4513386f644d2897c6bf0d3d44b61e783d71a9d44ae72682a31bc92b960408ae4869f2b2c82d41db869e076a23fc47f0959447e2858c16a23b23546b0511b82a2121a889c1af012a0be2887c30b02962fa418342218442021a884cd0707aa392a129c253221234226aec3bf1ead0eee1ea83bb079a3572885c39915964aca5d5cbab26fa1412884c2532649441e1e683d11a8d440619e81bca1ff00f45c750fb80c204041c5472f8a761cbc7644d75877a35d272fc4ed09f2178219bc02b066d11262248e5ea1f3345c1df8e6c9fd74ce497e4d519aa20f2c7f550f39e1e34ec1ee8f06a1bb150c30350d58c060b12869c60321e9215e42b85cf114d42de22489b4a167180c16445178a2e146c9808e86a1470dec2f3508f8d861adc32047118e2240c2846cabb0c7941f61dc8d72a0d303145f446678cce493a833c5f7040d4196940890ea0b713041c45057803e02ba826c37b0bce13b43034ab9957209da820c6030d9540fe7208e23051e365a80ec45b07293fc671f8ff11bad406636f8b9497ff1cdc0824b3d93362cf447946018af61984282436d86da1804282484b97fe2882413c84f104e0b4c425501391e228342228a1085af273416b8a20a00f227442a889b10c203dc43441cb839620aa063c0c72135400e0bf84d103b13ff60e9818a8c07180c2ff850489170544245488f8806223a2c2c5850d95223e202888e9fe30a2c76a46278c4e18c43654c23a5c221525c3cb8702f205bc6114fdb8c5618ec3654fd9938e0b4450142d785ae23ca7bbcf771fb23dcc30a8f649fb3184c30b8f689f5b074c0c44fa9957618fa7bdc121024e06f27bbcf111e1a184478442b18c26142c1584f5b8aa62a22747d0111aed304e6098d569c5b327c97c8f089c5307ec0408b8b057e1e0c2824d71886234a648584ae99cf1b7c34d4c37836230ce0d5818c985f1af4359863e985705f40b981bc889713242254c27852e46fa611c10d0379308678882a31b99307e1388504983b2aec5494c1b8d120dea60cc37b0a09305e028853b2201305614d8e509827184c6ad4c1195ca081a607cabd0379302e0608024897b14ac25e4c0790622154069883e980b301468b85091a29301628785151b19300e678827502062fda5ffc2d113992ff60a8848897f702540124bf988221212505c297053639ea4ecca0b05a627625fbc64d058e150c2b64bf58a2a14647054bf18d8a1aec3204b15962a36425f6c2a31ed12fa65c5827697cb1044245414f829e2f8e0a5802497bf02441da4bd98a3a2aa25ebc1ab21fd2f5619f80ff03792f4e174846315c7075c7f846f1816232fa269c4d315c636621fac3a90cc61bc41fa4bd18dc2129426c4bcf80be016c0de4bcd8362416c7f785a107e520ce1fe88329797142c7fe4bc9a17245ac2114bc7803e03aa5e2cb8f02da06f25e1c08f03792f0615191ba97770ba40994bb787660ec42c284888fb7146414591a10fb61cb48e14117976e045c08c81151b2d045e639811718a92ede9848c7c97674d0c2f04af18a2a07ba260c4c115e12b2e2608aca931713044c54bb189824de23a9c4c10ea51e0e26087829017130440547a589821e923a3c4c10e8d0cce2608332975f130480943a789820e9a5d6c4c125892eae26093749753130490c4ba589824d5a5cec4c1256d2e6e26092c0972f13047ed4b9589824e1a5c7c4c124652e3626092309717130488d4b87898245ca5bec4c122e9031e26080c696ef130488e46a389821a8a549c4c115252dce260901c96e313047ec46cb89821b2a0dec4c103792dbe1978149095244ca5b6c4c115e20e1a0aec15f02b92b3e3e5872d159d2da6392900520bd2d964da844313612d862b1850483bf16bc0ef4b5989f2179a5aac185228d2d3e2b592ae969700b46084b47818248d25a2c54507152d0621486fd23d246c259ec2cf139924a6494833080070bbc00146fd8852) (ReplayFast.packedGroup 6 0x421c984c6bd0d861b141b64bdf8afa2f7a880d10104ed4c0e3fc8278a60328e497ec885081228da97cc9b7080e215297ace4b1b3205846834b2394d62c8c53b51fb9ff63e96203904a951b092425783ba92cf102453d43239f4a214c8fd832312cd287624e8491143a0b7c54652f1952a4282838ce4b052e378a3a9c17d02e61d4a513d07119860f7c62149d793ae2ba2246c41109190b46168927905b60b344f049d393a6289a973d2f114c90b4693c89cb05a228527a1c3cf077a3d0a971c1b103760d3a6aac8150775266e6a783cd1aa9155e028853b0aad260e42589b913360b544c152e190f60b6c45752799372266416a89809b7f49e414d82831b7d49e66f482811dc52dde5bb92b324f14b7e0458f7aa5b7075c9a452d995121a6a5b6c4c1037a2db4055802493cb13040de808b0049212e42582cd05b62792969c0fb00c94b3630190eea59307340cd52c5a6ee09424ebc0a3014203ec850497f93ae25fa5e1c08b178525fe4dc897f05aa265a93ccb7724f1469e0608ba8866f184c28583369983244447882db11991fde04e87f6938f35341e88f1c91db006c05780c48bf317dc2fc48dba34e236c47682cf138d280e1bb837f08d1161e2758fec86030c042c3490382a612b2465c3dd1981220650188cb120626e2422c29f1e3920ee42288811075280e96c8a029f7b02341da496992d20f341e78fbca13312d41dd4dd3836e444a468c08d0379153e79d8dd3054638ea16ec8d105ba153c47942dd85ba0b645104fe3a58a3f8c1ed83dd1e713f8e6a583d91a8d3ca645987f9032d3c9e84987f922853c5e7f18d4f1e960f7c7a34dbd896a080248ec289054236f2468c9b913360b7c468454f85b624721e3c2a10a9d0f061e083c707b23c9a1e0cf1b1e720f047944557a132155a789cc0125352ade05180a1156d0f1e78b83c71e254b1e5ce80a4a58b3c6c78b83df1a79317665682a318b9389e71382831cb94b069608299050631c2960cc9d04fe321295bcecd1c6a0a3478e52b3844e1412955c01107114a9605888848a9f19c42a747398e7207c260fcc1f265e3c6a951c27909a5161e2c3866892b7111c4ad4915922a0ed25d5c74f1e0d0d66080836d17561b0c1ac8354a53301145c752918e9a3cda826c683209a1b2a947c045155d4a2634a84b4a50f004c07652838a8a416a93fc6cb171a16925b2cb65137149f62d584dea4f72e3428245f98bf20e2293cd1150a0949ce0d391148c0f1b2c56586068ef700443bd52718c060b0a84bd0970b8949b62c1858716e5176e062827a8bab01149ad44e18bb613842ea525d9e8238fc151828d1bae17ac76a462d8c5a188c549837b15e51d363a68e49052a39ea610cc211c653cde71c8f09053e3cda92bc0c504f1488613b87370ce5484e54f83eca32b345c0af8da4951f4bec1a492cb151d2a9e1e88f4a9213242455389989bfb3bd46fe828b1ce91fa619889f509610c6e8c39212816b1fa405a831b142d3e2e910838893eb199c1178152934f46544fa89a69d2327f451e832112a109866da828b1d21080610082609ac3224c4188447113509861308f8b07ae35828c4c50f0a76462252dc3f914b549463c188f8964b21dc5928a109b23364492b8d16a49f27dc0a08a6ca4974ca44af5247941a285422388f0a47f0f5c73f52359a26132c6884d5d9aba355a919cced077e377a1d7c5850faa0ddc1d7498f8b563962222c893112e20c422291b68fcb48cc14f82851dd119464cc898f137626d449687e90ca212843f252339cba0a2471351d18512340a3dec59523a1134e3de84d2a46339a4726458f94ce243c2c78a78a45b3d0c1df8d4ea44341bc56550418d1219fc820518f835e463a0bfc17f02ea06f290fc41109110996132846a9ba309e49538ba8818b03146e8521d96e203aa8f5c6c50d7619127facf3f051a3b4a133c6e304cd350636286bb0c7d23d67fa88f523d60f046a052199baa38f41458ed2a233143c88c81f0875f16141d744ffa46e13f427f5101819203148808274a42b16141da5213a4560cc2907c6df0c7d480647d89a301a625428f1c6e70961412e2028a72935b4a9c1bd45858b0216124d5d1e311f521664da90351331214e4d689ab10a60ff442c49a990aa26a420089b692db412c4b64835849a298a419c2df254920be41a8833105d1b1e1f783ed035606dc36351fb926210241fe884510e9420e19f85fb0f052f9e2768be69ae70f5c1de8d729757420c5d551f795ba0f745d151eb9fea34f27d4c5971f5147a668d83d71d21475e36f8fa8a3a71b7c34e5041867e41028e8c5971ccd471619c86caa02f12a40c842ff85fe405c13d453da06214f452151c3828e44728dcc6bd0d6618f28a4c4eb02a60d322e3c3f30d861afc2e38a9e9ccf1b7c8a44a519cce46dc2048a50a36f21dc81a8896a36b06b40c4496792b2210c1ff8966a3432a7c1f94edf858617fc2f0435389fa0d4a734ce69053a0a146e34e699dbe0a2c6f24e539c4e366c1438e428793394c7348e5707923422734c3c1078a344a729cd0d1ca60f6c734518f835206220aec29d02b92c7607f8b1ca04f06ac8134055900601528a2c49f231d41a60dc90688c371b6430d44fb89da13ea32fc5c322890fd62d083f480e7197c039519188f213bc1da801f09e21092572c1fb15c929261518a488e8f)) (q (ReplayFast.packedGroup 6 0x399e0e98a9515e9265e344898d935a179a189c98d132e0c4c4954ddf8fe640948f04c1b88d6266c8d882ea96df26644f68317128d2be684f8b5109f22f92548c129198d223e4478f9c94fb0b8c172899b95f211aa10ac2151d9125ae1728206929b174485982ea831306c40d581888e1702343854303978e03ac17c80c1059106d615c82bb060606d40de493b867a02d2475c96b1299106620c8e5c90eb4c9c721431986320c4418f88ea87fb0ff4204887491cf0f941cc48b1943e101c43d47b99162101c54840ad815602b23d6c31112751db613690ba8dcf1adc3dc44fb8d6a239a039c073106a01cc3b682451006165434886370c6a14941198241048e0eec7ad8e67156a29f431b8635073e1cec1dd88030dce4ce427d855d097623544cd92a5197112ee25d893e89f744a48cd80c309f60ecc0098bc716de03b23b6c0730bca01cc34487ad0d2214942ca83af1006091c60d85bb09aa1db499693112275306e03985250bcd1eb603985e500e614948b188030482091c2ca86910d1208346ef85e7032626542dd87ad26163d6c29285e70d121a4460d4ddf80e609041238ddf1eb7002c1e882209bbf01cc29282170732179c3448691048e306e60d89ad07ca0eea5fdc3db19d126564ca82ea94fb4c7440a4a5195ca2b1a50cd3090875280e25a83a501e91116815857080e701cc6aa437f922204ba095d34b18e903d60948fac80e703d410b839f24920dfc24782cb00e60bac22c8fa5088901ce039837f01ea085c1cf924908820e642478241048a091c16581290256012402a837914a101ce07a8217073e4924120914700e6021c4d8c3d1001501ce1bf84b50482091c1bf8217073e451c024839901ea0914119868f00e612bc36187f9176226962698b0a922720646ef8bc1263d22de08f81bc903322dc6ad40738f06200c11982470b2e1e9440c84af07d60f9454f837900e605445fd491182f605c40de48799406269207ac0f51aa9206634287a51596169207ac0f5075d1ff62ba86ab9db6409207ac2e506fe09041228247042e0b8c1cc836b1eb6114c26884cf01ea1aac3cbc1430f3e439c1a992a325f11aae1b5833f06fe09141198241048e0b2c10e84d305761aac484930317ce006c0628fcf12a11aae19f87830482091412386850f4a2b2c2d283e504a625443a7829d053e37ba10ec9b9119a26dc4d8899925da1b548a0842a81eb1104247858b059603448a390e725f2087407a8a15122229a453e86d3063e2c0207ac0f511e24b2448940f5838e1ff407a879708550876418887711362274355821c8ffb20643fe840714311aae35585ef114e45fc43c4bc780262f1a7adc399091e0b2c7ad51b19db6290a2a1c5430f49353e683874f1a9d42fe43b883f062621a26aaca39080e2212680cd01016231ba590c00b0e9e2cca4a8c2530e9e48b2217cbe71552123220cd1b11a310ede2cb8419085e2b1c54f855286ff25441bf9229076e4c024a8c3b706fe0904122895104c64c02501c40710a10ede1bf83af842e0e7a1bfc20d04660914123837f032204a41d783b705ca18ec315902b1406075426d4a03848a08cc2b882471fee090423489a30cfa2c8421f91b7048a091c85f911314063552590c19101862c848db43b7832204a4175847108da07542ba932121ce0d4a1d7c245048e0dfc0c88217041a08cc12083b705ca18ec315845f205615c41cc83af161619f48dbc9fb11a90ebe12282470b2e1a7485f86c1075d444e401859715121a72883ce431db20a347a6502ba2a617ac638c5c311651216401859709090ede0c881291fee0bac1db81d521ce136c35a82c906a64c821dbc19108d615d40608edb01d640ac521801306ea0edc1dd49519346441c4a84303837a0c0c92b4951947a25442518f4686ff0dfc1208247048a4be488388d51e8d255e4b08789907e10044ab448385f20b221bfc20d048a08cc12082470b2e1654241837f26021b843d6437fa28e01241bf82e50c76474c35f86c10cba2ec4205c4d325f10dfe401847108160bac23686e114861a74544865b06fe3552241c5950b2e451c2208217041a08cc1208245048e0b2c3c4848308c20b8c58584d318e2492c7a390c9a36e10149974789a28e0b9422f91d31616195c32e827509a5120e8a3804910060b2c20582eb067e180c241839922261e24864846b06ea3e72889cf5b21931b8434e83af8cae0ebc1dd4f5b888211ac1ba8a50890b1a7435f8f5a8907196c86480ef090a0be40a8881f0e15102e76d880305d60cfc30182c90aea06a40db911308d62eb4241840aa6af0c1c18286b3034e13629a5c0b11a0d1e6e3cd842a9e8f392c3a78f46a05740ac91549fba696285c18889faa6ab26d424f892ca4971e24925535183a64c82997ca11265e0c4489389f6a69f040421d93258d6a4c929a1d025255d2c8685f8b20a6731fe42e28307060a1704935532f94220c744af53298cba2ec2992c6bd0d860db2991c18f028a2a5276dcedb0b894c860c890911f5d3b6e3fc88008cfb3b6c33e4c718ff2457a4c9cc85051231c23fbc85b126627144c981c10fed4c4e6d182a11d09377e67683c51bbd258e3088d1492b7256c4b1530386a64c0c25947338e6601628d8c3c51cdd3b6e8d88e81050a3bfa36bcedb26260a2436b53139df20a1473d4edb9ed23b6c1468e48a623) (q (ReplayFast.packedGroup 6 0x15a45298a5b84d64c0a529c80306a609e440080c9085e12ca499c9c1046e04ac462821d17ce24cc10c91e1040e0e6c00890cc926708741a98be70ad223e42bd857f041e294c269900f016a38b474a8e331e2224cc64f4a5384ee052c13a424b843a3f7c11989b926ae092a4e0c23701d1267641d899d11e926fe14c8818933b249420cc291052a106245ecd691b0e344c0b48c4c8e9b083c8b5424b816a3dda11bc41d08c2075c0958803043a04d43a681f9049608dc0fb8aa90eb11d3681391ad02662dc41a982770ff91bd60218b8e82571b8437a812b0c091bd62ca85970256087411982410e9a4be47ef8f370dc2200c0748edb1842267445e930908761bd4834499d81d2308479b86ab117b491c18e88bc8d571aac818474d906e24943a68fdf118a3b6c8128b3d248d24be919892f053e36741df8ce2925f37ec41cc3bf19f91bc62b18205043104ae23080e9043a091c120812b11ae04ac23080e9043a200c41c84530dc220dc4928241048e08cc2cb8595080e134c49785630a0a1db44a086f1053221d2497c399043243142a88e290a0a0f943b68941122524964dc8915880e23ae4ce82df11a504ae120824704661184074821d0b2e165440188390dc240341c9801311d620dc10c82050a0a444c3b684a504924be42038941025523ae120823301d208742cb859510064be46108219040a14143b68a529073090441c8461118a03a410e824711af4be4467cc21245a271a427c39923c2086241cc21d0b2e1b8480683930022005410c81fb256202045f487fd9fbe4be23fbc0c504e51fb6957879797da1fb49498d9e8deb249421b44a389462a2a33dc9c1119e24bc7b1458f88be1ab210ec3b7043a07541228247048201cc70f8796843b08748768072890b23ac4dc421d876e08cc1208245048e01cc293821d071a0e4c9248461228e40341068013090a065497583ed12b5121640185950dc2180c8a68485094a0ed42c792f9025748cc0958c068b1f200c52990bb04da2a7c4ad421d80e608741db8233048209141b5412b8de20a8c095440b93721fdc2058d5d080e1844427867b1071102e4df844711ad0dae293859906a6437c806801508164c0c1aac27924e6135a10ec3b7111201cc29383b70b2a200c10e8217233508760398527201a004c2ca83b704660904122824705960bac1068217073a24543fe85271006180c19f900d004e005486f86e10cd60dac37a84d508421e941aa917714b6491c2c7821d1ac222f40588407063a41946764a5b94a62fb460d4a5394a62502504c3ed07de1adc52d4959880e0fec530895906422822386cd61080e1c3260dcf5d1ed2067c724465183761b241f844fb83564b8a1dbc0730a4e0edc1b044959bc6392c1518f6e876f125403983b70a4e0b2c2cc835321be403400a84fb0ca20b9413b4651848a091c0c882330482162c80784d30ca113ee0398527201a00541db85990af6437c1a992eb032a08cc1208245048e195427d827907e2134c4294095828a025224ac3b70dca08cc120824500e6149c975859906a64c3c60d89a5092a09d260dc57b067a403c24a910e89f7062425a4495867e0aec3c143b7848a200c03985270b2a083410b849509f60edc36f908d071a12121dbc245092a1b9c27d8217041a1654120880300e6306c70f838d090a1acc44783f307da06c405583b509120edc6adc4231349306e24a8217046609041228247073a4c3c0c892a31616306c5f6924b0ff212ea60dcf631f7e0a7c73a44958466090412280731c3e1a1424a82e5219a195400a8d5a892b1a140398e1f041a08cc1208245092a0e34866801518360b8c32a8d5b84e6269232ac8b32551125634780731c3e123c10b85950466090412282471006149c165839d22d22c2c44784d306ea0ddc94b850521920bcc17190811716424c7d68e67097612345f684950caa1bc4308912a8de31bc46ad4495a2d2100c2028494a1930b2c9578b0b21922fb66f08bed1c914c3e70f8072925f124424f892ea5a70fc41f785a30711425e84b88009eff30ec61c82a318a52be65a8814915f124ce28c89bc916b0bac81288fc8fef24cc4e284a30fed0bf615d82fd0d951ee63dc8403080a22d26a7c0ad07e50bd617a8d4f10ea0f446ed82a31e990bd691692d31efe37bc6b382f51cb94b4e3a783d11a3148b6150829f19c60f446cd4913922648b2964c33d04e54a9627192d102114a8e447837523f5163e9238d61039a163a8e6cdeb05163b9a8e2c1ab09b9163e203858ea25344a40c8514d8b2a165c19f86032082471285fc30b0cc209da52dc1ab09b5256e52d895b1131294e20390be92b70fec52948bd92b622f2590c93b16412a2e24c8a8aa1332aa484c46c7869a1b1a85bc05d015d399e1f285a49093200c2b183911092444a619c67f0d122e92456c00b0e9e1c7a455c3f3179a30ca454c2651335228e73380fb103d22861f8888e90db4b4c0124863a16e26e2424cac70b7616dc9874495908622ac451849510dd195642488a910c62284456886d115e195436a859b229947163d28484938347344e050ab8d2242aa8dbc461073d415e3ff8b8f20ae03b28d8c4610735206640c8f4ca3371b8c846517f831e424488e5141899e4712894c0eb017e063a7e7c02f007231527d2c3a5234612d27cec0a1014600927adc0a10146) (ReplayFast.packedGroup 6 0x439c34490d5109e083c1c8884900ca074c991449d848215ac22c862f04320e64427812b06ee420c09b43238286090408286090ad6117c2328c2f15a6474c32a8663071a06541f6849d06463d3a331c655028604142b58c2f23a6119422f8241093a09044848f46893b03a4205935480f301dc03c8ec28923124424e8a708cab04142b58c2f046622cc0a191d308be2b0a0a1c2471006276422c845f0caa18bc3128142882301a442741438d22149455485a7096a12b45f383a506a6198c3c1928b082206b40a148458522211232ac9d90ad630bc22f82330caa200c2b58abf15870d4c1208b0b08163ebc7ef4abf8b2a1a3c7d449d9a39e041248ac91513b1128e8b8840a893f127c2514a8ba0223ca217fd0111e4d023e04782fe94c30f4c6b941e983d2302a52dc5bd180510462088fd894a7004483e4a4b835e35c250ec03d178927260448aec80070a1400149c190062b0a4cec2991e0d17f62fe90a492a34abc995888e928f08648f0839c926714745b0492f95f213c484f4925881641dc7ef4919881617ac7ef491585be2722489c3791a9d180e30188b085af0b5c414840913cd23d655e818e91af373478581611a75234620489b6919f26e416e8837081223aa458cdd30589032613b82750192424a431c21307310ace37084a5056509265ef88d104911bc617193488c033ebc2f580ff101510be43188cc8257083c93b4105843a090409581051006180421789d71c3e200c4eb80e30466091c86591b717b21d62351c1fb01021a8a217c247020a180409588b11c3e074c378842f031e05245ef88f48de3091c082860102560d4c37888b101c6074c401842f26a2063c55e9279040642e2217c6e501c2038c0e98171095a387c1a98be710064bfc84d842f0a3a0e7c10c812103f602040de8b97179e02b48ae910a9163200c4eb46f183a6200c7ef840b1f5e03042f580e3028e2f54373c0ad111d180697c812b06a6212c7ef8faf17ce200c08282331166180429387f9048e1b9c5e38249043d1b9e373810502560d4c4258fdf1f5e051c5f388030466091c45987f90c02149c37881d5031e2f1c19c89510522094a378c2dd095a1bc4458849d143a124448c48b19c960a647b7484b88164be2373c9b9122a20da299cb0b081714cc20586e7182a3662373c2950526369a299cc210a07360c72082a11b2d04ae10e824102550ede425840522cd08de35a9308825704148738b0b10063f7c11b89d70466091c893812a846f04148738b0b1fbe08dc1db92910466449c400934322e10ede11b810521ce2c2c7ef888f0466449c4009171034611ac1ba8264846f04148738b0b111e45a411b90e72522091c0c4918f2116292a11bc10521ce2c2c7ef888f1006091c2cb85950322405c8c7868f08d6171498492f68257038407181d31f5e454c281833f028a063c5ea868f01563742082c2410a6604ac1db8237020a1b9c610871190761014498410582560edc2998237111e3f7c40181050b2a165c458826d0e2122c63018505153e158c10283770aa51fbe16e8405106d1e965d58e328de30a541488e811cba0f6c68c423781d214cc0958241046e1bc42cb84b512123e1424a46f182560edc1208533046e223c8548bd704661bc484987118dce12ec61046f1a5d62aa41f846e7825614cc8b482db083322c41e4c40525c908de119853302560edc1208fdf048e387c06080ed002608dc27885971f5e12d43fc8249249623d41e482911e8d08de3738e1f046614cc09583b70482041437882471006106484c8ac70e221db425d82368e93073c946471184660edc12082471006165456392cd0eda083c8b482db11621c445b78f47093e251a388c06b0976206414c86131c9910661db82411fbe030407680130ffe387c1198edb048e0cfc4018f7b0e2202bc2ca86030e9203bc124924b08323f9c785441988323d1a3a4c4af0f4a0fa448546e78dce15a4293839e8dcf04147eb853302560edc1208fdf0de241ec401871110061b9a388c3530dca4bac5bb8fae8dcf3f5c70f8595259a15fe107839e8a6704ac585436b8c020c2a082c24102560edc1b58105048e2c2c26985330a4e0e4c8068219002200543f78abe8a670b44467440b852e0a4414c8de886d709043ff810502560edc1198b0b1fbe45c42f58fe10ff2170c1a98219095e0c2c1c886e703620fcc447410584820dac074812b076e091c2058527201a004400a8b0b09a61e5c39b827704e64abc0828fe1071e0862205c0e9118a233c585436b82560edc099836b06a617ac12083b71fbe2c2a1b5c24102560edc099907b0466460c8b88b0a85eb0dd4447424ba55e3cc211bce331e0e14cc788412b8482092c11b80e9043a04ac1a98803048e0bd4293838d032a484c49792f91842256441d42f581d2235c0748453106e2494269842306d612cc23982f486d7242446a90708497090412543559b7e4af2125c12b06d6102c125823306a60e7c2938599201a00541aa436b825615a4554840b043a270411b824711f215fc1b5899d1225102e095821d13821d24119840b09a626e41cf8f77266e403c05a440b92661d2410e858b025608dc4e082470466123c1a9839f032a24bc52d80b504f230847848711081524be41b8925125e489c149829726951d260958933043a083c52982c30e920b02529c8f90afe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf0242fc39108d62b8421f47e78a3e200c77a85630a0a3bd430ec56b227109ee012820304f5186677a90e70142028c40180fb042e083c978881f111d0ade05080a31006060c0be82b70bdb03ec9a342b7841e085c77a856b0b92155487386190bda2adc8b687e7056e17c430e89dd0812218230ed24513ce18723f3c7e70be2217c4e68409139d186687386188fcf21fc5128409144118663f3841922d20b7c30c47e7921e20c4204890c8c334b2c30c87e70ee63bdc20c4efd94223bee20488769def0adc1a44ef5a1ce4c0209bc32f21ce04dc98048ab9156410a273c6b509cd3bae0d991b49dbb1a2c340837b24f53b0e051900c878738dc1e18e3e9ccf08c48c14e4b8322093c8bf822b03a62f1a39cc5150e71392632e925e9c8b0d841b184ed255530665ac852d1831390611f82189c5b031c0de4e29a67e0baa6fecc2f0d3137a631b91629bc73a84707828d1d1516ce2d986170c2a3a120dac1b52201373639b918722bd077e1a881de9b7f36fc6e644478392111c2f782df174d374e82685e49b9b114c1ba8735238a0fca6dfc3750d6e1b0c2298ef686ef0ddc1cf4aeba5420b0c2de850492e7161493f42238ae6088a3c2c78512e62baa1e2cd4d1e3a0f147954d97879e2e8a5d9c51f1765360e35b912e978b46cc5e24d738266075c9474d71805a44c26aec0e301c2079c0128abd25bd018621a8060945328a4200888482cb070404e81648e831ad43a04d5187b6364224bc49725e62572698c6df192a4ca4673488b9116452a207c40f0ae934b627684f11571337e64081151b4515262a49054993713f4819406180c2043260bc5ab182d10c623592cf08e1031e21880c686032e2c18086ca992f30f41eb8c9a982b18cc60a48b782de22da481c32d1205325635b86bf0d35319e0d892d52715308673b85ab1cf1307672283bd1c9d306e37682911fd92b2e370869a928b190c39385e88f5b2b2c1c443138626251418e87ac982b480c89a4a8d895e2a34100470ba66a1c2c10f4abf8d222afa58ccb191e0a3a1c1458e0a8a2f145c8304c1183ca018c0124c0b8a560d921b5c80306d52fa65f4827698070b6c5084b5989da2d625ffc237087d2fe62de80c883db07b45fc8f8f0a223e325fcc5090a163e424f5c99318e925164f5894497db0a748df499393260a1414f8c9c97d34a9c52746539cd2194c9184be38902450a376cd510dd92f7e5ef8d631b1a0f646c34bdf97be3e341ed8fc697bf0f7c1ee8f8894ff461c53f4bd589f213c42b68822978b1fcc10c4bb796923a0c2888e849693143c28585091d0d2be664d8c83051a3382001c57300052bb673e8fc9051a3bea572ceeb1cc20a347cc4acd9dea3efc1468e749587337c63382a319010316360869a811f06f4062808e91e739fc702828b1df9072e15b81ca90f70adc47981c710f5033e0db80cf01591f9633e83cd0fc923ce15b81cb11e52a9e8968aa71ab129f670383dd19f129c66da83dd19c929468a88bfe8fcb1f94883496392c634620e5c1cf0395293e9648be8945729dc24b8a6c93b32edc24348ef82de039245cc0110036244a412c8251171237646e88ee932f3c741468ecc930731fc66d828d192d254666b8c95051a31f2499cd851a620a3468848d5848a04da467c6b301da02fc18648498d1219fc2ca852521a64b342de8a508f7b2b9410346ab871a0fba0a5c01f029608aa24fc4650bc9123672f8b5f0919124e24f84928cf70c145668be28a7f40c4869846a893b044c4a143b781c21a8a1bbcb45072d0bce2ca8c1c84971b8c22f8644843b0ddc8d0414385e60baa09bc247028601cc10e90d9076e06441258527042e090411988350b2a19fc34481370bce458c2dd907f073a135429f82eb210212249258b0b097612746f1453f8bce16ec27c9163106a200c1719041204a254482a84bb17f245f433d41378286087440188350b2a1a241db824b042e04dc1ce84d506ee223a1dbc6911069092e0a1821d0c6e01cc5a482330a4e458c85d824721b21a442ae86890b2a0e3410b820d0482200c0c9824b249212ec5859231076e127488483d5051634b224ece4b05163b721dbcddd1b32317c6d6853f00a6143c582424b945629f20a1c3b70a4e050c12082470466127408291cf169243640c885950d12436409988030bce064c80684f90b7616f483f80110496081c4628219071e10dc26a92af09763c22125c6ab21aa06bc0d480ef09b2492c9578dfd119e092a24ec143100615ac8f586f706461ef441a43b790920edc292824710062d242ca849d041e24cc2de927116922354462916721562416202898291ab473c4c848498ad612760a1839e876f050c08283238ad6190a0a1c80302860c8c24e83b68cab241448784011061180e5a48a630c5e18943c1449d84820e4c10c81fb0102149441a85950cfe1a24806819315ca004409b8505182216f481890f5058a496423543b79006050c191849d0caa14941208247046617942f385950b6e16f430182c3076e23144c843b78646200c0a1849d0a4a179c2db85bd0466091c12086550bca165430182c320fe118458584bb076e235478546038a4a179c2de85b70bca1a240fd820f0102293c1cc884f132e0f9433180490c05198e07487ff21ea4ac232ac3230286200c24e85e5048e06442928ff7093a458c7f482410b2a) (ReplayFast.packedGroup 6 0x35e211dc8031eb504c68408fac81cf074c11d80e705d204c417dc1d310060ca43cf90b1014603ea138c35701fa074c4018f5b0f3d08ee174823b01ce3fcc19484448477074c07380e3044a06364018aae81cf051c19e880308c611740c680e101c63dec056823b030a240c545842301ce12b436f91271aba016c1348be88477200c0c680e1028e0cf47bd80e3015a074c19490910d4609a4138823b0d7e4a9c2f5830884e31acc118830a84770ca452782310ae1063622e8463028e074c40183290f3e42c40c689030146108c07d880b04e22a2c07384ad0cba449c11d8ce70c6e2f5a138c80303a60ca4858879f014603ec405845d028e0634231890308461194056827105f613ec3e384ac89f7051c36f84a90cba199427d42fb8d6e1afc2d183e905f62ad44e04547855a151a526c25d218513ee27d83ec91df02fc4774a25995a0a34647496392c63442510c5ab1a2906d65c581b4939f16ac71e49cd806625b248ec40b137123ae678840a91cb1a5490745d78b5e175a43fc55d00e508e611c8c2e886f4c9421b46ef824e0484963441388261fca35cca4d02261bbc03844b98a76143c0288b04860f1ae471883071d2612e47818c9d00a221fc69c88b181624a7243fc6b91c6212e478183071d2614ec64e824723823c14392900520791d8e1228fde897312e443f8eee89730c1c7498c9d00a21ae4718802d09721d8c7748521116201b437d86e90f021c948398ef31c3e436c78292651a7122c625c87631dd20d9c77c8521193a1ae4718802d060e3a4c0588d39042e3b5c27486fb0f0241cc86d8ef28ec71d8c25c487f897221fc3b18ee890ff12e4290838f06c91d8e1e683b907a23bfc77989851a7112e635c8e311b9600dc1838e93042e3b5c64e8113052e4c6c5a54307993a0c1c10684b91dad0c1e183820f1e0634e412385ab1e090c1e183820f1e061ae4718820d1dae32748e08725200a1d8c69c84df04863f7c475485f8a1e2da48e0484d8a1e014c6b84307821e083c78181e50d7238c41068ed7193a00b48e0872b0e022efc777806323c2104c3f980ff21ea235435e84b91a72090c1188ee309ce0c1c05a80a125e112e605886b91c62083c78191c10e561c049348eef09723be408c80708ec7083c78186b91c62143c9c98ef90972417c77744b988261fcc1c684b88ea717ec90746b984263c0c64e82411e0a08fc69c82091d2615d601485090162305a25cc3d11dd110be400857486ab0cb42a5842f266612e41aa854b026e0cb47c08c1f09521a04819905d227216844c58d97001510be2a58137085e04dc2a5832f1e1e0cb4873823f1c7e3e040c18b0b053a375a25cc1370a9612e4196864689730adc35c917b09720d542a58137065a3e0425491392066307a35cc4b906aa152c09b832d065e200c87386b90d6a1b0c8918763091e05cc95790130bbe17dc5bb8c1f24ea0e8436d8ef70ee21da4201924e8d730adc8738727255d12e62a58137085f0cb499a43558a9604dc19682b7065e439c350902309ce483c35c8441255e10bc25c93351006028c050818302121cdc1aa46b9826e152c196864721ce0cbc09b82b709ce483c2358471065a1ae21aac355123a4afc6ec44b9888212e495746a98ea61aa22a5c54b0d52439c3a9c40311c1152e2a590e70fdd152e15b832f10061b7c2fd863f0bbe152c3408a89040a17ec55b8ff70c99152e15b86df0bf618fc2ee85df026e1d8c19f832f10061a7c3658a9f1efa21342a5912710be01a4678801b0ea60824127485f857a217c05180a12349217e40188b1049e010c8c7484d8bf62adc3268731231e441458847ed99821fb459e8e0c8fdb26e416f89988d730bd41cc4651873e4c022f6c8d526010cb6196855d91aa43b2196c55d065a14ac761432d8bda1574295832f100606440c490a7201a093c00992110ca214ac1f88a9f258616f419645eda1b2157619786a10fda437c27780450eaa05c40bd90a70bda093c15b88030aba06dc0dd808b11ca0cb406081e913ca016c1ce8a91043115761978c950d42429c2f6855d049d031635089110d7203123f6c32f192a17b4853824f0312157435045ed865e408c64a90e71d86440c27790330bda0e341f6888e8bdb17b419786a10306429c2739023056e200c87392070fda4abc570843b0b8a134c21747ed865e1a840c190e7214e1e5c58545ed865e408c76184ef2066440c3508183192a19442dbc3ed07e20e3487842b7865e04dc15b86a10b6e05f40c180a10146200c2f6832f026e0adc35085b703061f9c273902321ce2134585880309a6102c2e2930105d6217c81287ec909b08fc2db47e790061b7c2b0856725b116de09b832f056e32542db81890d4218642aed2110ab91946873888e8b6f0cbc09b82b70d42186490890d11aed157687388a0856f084c1978ef5026e16dc15b8ff70aba448c2b58217041e0b1c7fc832d2272392a2dbc32f026e0adc30c8ef50ad6147c25485e7227216f419684eb16ce16da30cc213049d16de77a856b0a3e179c2de832d056e0cbc4018563151204dc8738213200215ac28f85e70b6e44e42b1824f042e083c472911d02962bac30c817b01d64bfc3f38f7b0ca2223a3f3c84d16ca306c3f8461995d223147f642b7842e0cbc09b82b72246083c55b86190a3e3bd42b587e709fa2a5c7619033118a)) (q (ReplayFast.packedGroup 6 0x2dea12cc59b04b507fe172865f1fb5037685a920681b7141454487830d3d02ee1eb80038006429c68a4003800a0f4c6c380031af200c68c8900d0026005427f4003817633e41e98d870a2a001405b80dd1b1e14ac8008015189e000c6c08115184e35248b08d2300620a2c47b8d348063313c01b80312609000e627852b081a00dc28a81eb0aca35ac0298b911a922c3c31b8d5722c634d422e800305da0d346934031816e1c8c395878d0e1e036c08a81131b02352431b8b0f22c6355c69a800303fe00c469340dd817633e401b83d31b0e145415180dd08e61dd439587290e1e1f3c81483a3261902ee1e98d87000a011486c90df1b1e112c27691911af2113469a80bb0952061420a8d6b09c236045aa8c4f1a9200b4029918b162e096408782a91a461dec10344e1882a35ac02290d907a6361c86f80052322113469a8d791b1e112c8fa87950e5a2bc220ac3d31b0e00143aa90d91b1e011422590df232235e422684a9030a34d405d85af09de0e34627802d09c2105423984af076a12cc44484e289c3145482444a99a6a355c00191491a4d000e28a8002889b13d427883d31b0e1134002447d811a02b41d9444d81823ffc0758faf030a2a2c056860088970a3414f8d35168e355a002c3bd0009109e25485c4800b19d450e91030cea28741e98fab14a62d8c7d8844b089a37dc21381551eae19c4853902d1cd647fc7d080051f4e1ee423dc11b226d00160028a1c889b01040c18c0101d9112e1218a1c8893138c0524427943a109c0028fa6884f19d450e83d31f562d8c7d88a5300820d8c853902d096a12cc735845308e603747d08c012135037681086790f2900161de867514b600dc1de867507a63eac5b18fb10546294c28881f50e561c3c3d187931f4240b422586150c1a109c0aa818701ba00147ab80b3089219c421284a714ed109e60084b5213613242138c290899112e5b18fb10a2207d439487cf0e561e8c27089270ce23bc47ab85c50846061c23e847b21ee109c22547938e521f3c3958037054616bc3c985d694b7429c7354a538cea2d8c2c58a5304863252529c32d008202949d0895a943b0f5c6ba49d18032294a2c1c065143915062c1854092270e3458d401d803a244a43dc6e113a1152e165854a839721ec26481ca8e9307443a4494da3be253245ac441116927967968a8e8c5b147c31643038a3e296a011c0230605079e0f389e495970cf48874ac98a56428a529c01d14a5292e2298a4a922700444894a93a2261a82518c80325b11cce39983709403101c1fd8a3093a3196c92a48f58dc6191413390669163200c0e988f491470ba43214839808a2742415c56916c106fe0df81c1038620aa2d2c1e7230e0d3488d454d8af2169221cc43b087215341c347a193fe1024500477f85463e3a37fc6b31251065637f8e0b032a0f3c6f746ff832a37bc12383d119f906563bf819518d61bfc1c78df500a60e4c7018dd902321e846d3883917ea35c241cc839048e33f241cc1950dfe0e3c6fa8dd90726380c63587a11b4e00b429486e90e4a014c05892651c1609142058f868f43084c0ca477f842e065237fcb5b0329149e3d086fe83cb223c20b905c832b31ac7048ac91b4e1dfc0f288a319fa22c47058a930596149c41c8dfb0afa065412291d7081626e430b8e0323821c94802872b0e021c8c3c0850f005202c45bc8b6b1bea043c1c688809073228c41c4ac9916209047054a9395263762458c8a307ae33f2451c8b111463822549c211041a1dfc6d348b180820d8c70488b11bea0e347018247047e369c5a491c10efe1c948029393041a3762458ce0910be08fc6d3450180a600b46b881f10df205a442f81c70e461b54280939a914716ac89f8e0a8cef143c0168051253a19dc390477f9b6e01443bf88b119f91dfe6db853b0efe382c8de903c8eff1dfc89f8dee8eff0f4467e83cf048e382a33bc725080e19da3bcc27f060d150e28e92bb0ada150c5f3477783623fbc96946f58162447a2d6c06520a200f40c186ef0b5917660d881ab03151756094923b01d2439c55645598eee1dfc3bc874b0e0615622d1c1830d410df62d1830486cf448c6c18a9280cb025c032837d0baa090c1b386f50d82091c56581eb00ca2c822eac3670d7606b40c184da86cf090c04b806506ce0df611f871e86cf025c032807d00161bd41b38307177a0a148dd4367812e019403e800b06ce2e1414f91ba86cf0194005803b06ce060c8f287290f9e47242ec436780ca091c00583cf079a3092032c6bb035a0d9c1be812900ca136c0c18f1280cb0d9c2ea837d0252200c04081fb037206ec362803d08e211ac1c68065087e030c56492d086fb0df431ecc011fa50df60d686bb09ba0df4401863d010207ec01e80a11146223a1bec1ad0d76137431e80750baa06e4362803d10064abc21d92a5087a030c1be8ac98142009231ec03d06c517561b386f50d761b142ea82170c79175636481bb007a0d9c17480e906c60e341f981ad0d76060c26d888e86cf1bd42ea8bf106ce35022eac08103f639040dc86bb035a1b141b3807509ba04d42ea9015255d293e5ab8c3517022b2401685730e711bd611f86f48f8f136c98046f596c6025c45646659372262416a89a08b470cf40d381b1028e1bd22b7c205259913ee2928c3288bb345469a8d570ade) (ReplayFast.packedGroup 6 0xc06005830086ff002c1bf47d380161fda17ec00b05f9023e005808e8c07002c30142f380160bca124c00b04911f2600592c68f8b002c8a047a3801624423cac00b269d1e4600590568f0b002c61541e78016079a3c1c00b16d91dee0058ac88ecb002c7c5472d801649421acc00b06b1181e00586068c5b002c316471f8016495a37ec00b25051ba6005926c8d97002c90a417f801605fa2c2c00b0b091b2600589ac86db002c1b6434f80160d3a362c00b20b51b060058b868d77002c7bd46278016189a358c00b1fb519e60058bce8983002c26046758016262a330c00b17610cce00583328c2b002c5d743a780160e9a306c00b175917160058ba88b67002c5d245b180162e721bdc00b06f5164e0058b9a8aef002c5cb451b80162e3a288c00b171913fe0058b7289c3002c5b844bf80161b2a0dec00b037912a60058e2c88ef09fc14b8dc688e70a5c6f5445d85320652226c00b1ba2007c47640c9819242ea173c0130f21053686182e70bf61b8c231814d0c82099c1368af287fb002c55580af24390a26143828903290dc6727874f1e950cfe00581d3181d0cf600a826b23490bbe35f93a08563002c35a86bd0d860c2c8d342ab853a00dc3b24221a3c2409486241bb8562379410782b11bca08846ed82ef0376379c1558d990a2a36b462f802d00a22b6c6ee81f10df20c56391878107f60dc2177cced03760f5c6f342b18376379c15883d719d90ac615581bb1bce16ac62f8d99005a08846ed804116c60654390835f0e4a377480284df0c221f4c6f042ab8442429c6ed427d801644ca110c1bb079e379a0f7c521201906ee0dd824719d906ee2ae83d11bb506e6148827d052636520d9cdbf110906b630584da828722742c8889881033d141ee8f6680fb16cc3588e3880db44941cc406580161a44301400b810207ec032806d0016086202cc7290f9e175a005c059054a002a036c21100da002c02c878a80eb093c89c822a80db01b402c8363001501b6036800b00b243b4009833d06c213bc11580410d76093c03a8a5d10f60cc203ac00b00b20d8427884ef00ce43b400a8013084a0ed460683bd17e501b602c930080cb002c5ad805980b2085c005806d00b208440a181b900ca02040d681b3169a14ec0dd8b530b5640f412182310f8a07bc5998b2d208a297c2b9938d097e2d5a02cc14300da0194005808104420e3c1c9821300ea045c5528b3b00a247c403786fb0f021d2c37e805916862cac03e422180da02040fd8e4083bf245446e89068373050c036823f03722d340328b0700160cf40d681b311aa090c1188b53166608842d589f112760a8425f8a4e8373050c0368065001606e40d68393042604bc10b84731661050e0d6800b028601b403281b9072604bc03a86c5071e10f40ef8b4e8443002c36086bb19dd050e0f5808103f608640368065154206ec0f5800b01020cfc155850f12da18241758143021e0e348b08220855701b4121806503be2c7c5da829d161506ee036913f001501b646a806d0556077c040833d15fe06ec57d853b0a1216ac81e87cb0f8a1cb482291c1077a2b44867823d0ae62b7c2c989f1161506ee036800b0726085c56e91ad08e501b6155808100a200a446a81bb042e0844058806d0e061ba43e58725056230b49328b4c85630204028853b253a40f45a941bb83be002c0dc86c503760e3c1c9856b087a01d48d692ae83770aac05882ab010200a4028806d0e061f2c04081fb043208f415888d503be002c36481bb0d760cfc36282ef22ce19141c6846507e620bc41388e105b20ff2177c08117424c5c5d142b1867a0cfc43e886f10ca216c18882cd17310aae54e88d507ae2b12110caa515822b145598aa106bd077e35d800b035a13741c9833f2492077a0f7c0810a76142481e87cb0e5a07bc1de8b3e83bf002c04081fb03b7429c10c41bf8a76077a043c1bf25da209203ec081165e0aac598400b80fa076c00582451589002e04383dd0015021e456823d03b501f60ed823d001600bc18a8081067e2fac4d8807d04421c7c043806515f62c0c56c828d056226f49378be115b9076e00581db05de01cc12383d115b90bbe17782cb062a2c9a177c24103b7002c0ed82ef0442025c19e845d049d0bbe3fd8211045a08fc040833d067e113456f8ad915ae0bbc56e444d845a08fc22642ef84fa0bbc155897a889b0cf419f91f707ba2ee45bf8b93089a09f4177897a889b02045778b9284430884032808683b7113403e83150102076c11f8afb15b22c0c158857683b701f400580810e3e021c463806515be2bec56c8aff1606093c14f853b0b62086c0ed90ce889b002c19e8097089a11761a68784889b002c18a83dd012e093c35d86c10d36020419e8c2d186a2ee405a8eeb23f22e4c158821123ed0c564d8831504261c7a18ac45d089a020419e833f03d626c41108b0315be01f456c828d042e2b74155847712fa25ec18a82b7131111ce19f88c50ad6236a22ec00b08ba146c01d821303e21cac3be8473089a0f740058221160648e454e44738016113412283d115fd1176109800b089a0f44568444d812e0194109808688970a8c1468ceb0bd634aa20ac51707262eda206c6610cba14ba11bc0ad07dd03d60e980f5234613041ce4109846e04220b0c16119b10e8e02884ab0c221f245e5425b8386))) (q (q (ReplayFast.packedGroup 6 0x7540c5423b8af613fa0f6c0a5023e04942d841e78dde11220bac787267505063c087c1181104b628c8792811f2df438f405f80be080c047412399560f5c61f40fd9a0a0f5c71f40c79c6a0f7471f40b384e647bc13a4073a6ee23dc519404b8166012c230846300e6439c05c88f916b62ecc96240b380e605040e980b3035e4d1a059c0b3009611842318073017240cc87380c7028203f40c3846308c22ecc10b821317ae102c1f789a8816705040594073828201cc059c4a70236090c3ef4073818e0504025846108ae118c8738155021e048c03981750846108420f93450166007c27e81ed076a04b4121823f09a608ec80f8712825b012c22b8461018e439c2318141024604b4039c14100e609141238ae882eb05d402590e708c617920bad0e70096118404d81410096115c23080c7021e439c231812302aa07b49bb823b1f72250c7c8412d8bca4b12091c2a522060d8c1b0806721da3f44009801509de0ed4210809b1af63edc6688fa31f2a02c41f18910818f439c025846308c20504063845703a604b437e86c51cbe13b41b081e704761bc403981ed094e133c091817507ce13043b284f9021e35dc0c38231042215c413b80b30e262fb47a1837084774ddc0ca41e782ea06dc0a090a082eb012c23081d308ae04b406384cf21ce129c260876502820bec405412d828206bc0e9804b08c2031c267845721ce129c0a38765025a00441b1812318ce05cc0ba8073029b084412741238a6a0e0c2c9814720dd031e025846108ae074c0638123122620341b18361036205140a4801109de0ed496941238282012c0e98123029a1f7c11d414d8096074c26d86b70d6a115c23087f308c6439c0a6801b098201740a381e707e23fbc27e8b1d1536401a0f3c04b029a115c0e984c1028e006c26d86b508c21fcc23190e7070613e458e8a01200d0536025846108ae0e141c484f70eee03f60e981411271031e0e984db0d660504025846108ae04b45eb90a901fa4904911922509ee13e496980c7091240ca0a0c04b028205240b6817108c21d5409081d30475050602584610eaa038c070812908c6439c0e988030d7602b40a084a7030a060c0a681e7152a20bc04688b30bca4ddc4d3881883cf006433c83b11aee150c0cbc2410431053602581290282060c07080e310061aec05684610eaa439c23181850d7a129c0cb814d03ce35dc38585e50466111487793770412206412982911351079e33483531aed05362bd8d768283074c025845708c2053440180e101c61aec0a084630eaa04a409084db01721acc24481e70477080412483ba83cf08fc1db8218829b200c02580e101c61aec05690e708c6179423087550252074c23e814d09b61ad41dd8181047e0edc55b89191351053602580e101c61aec401847d09e2012c23087550252118c87381d309b6166435a8d7707820edc55b897e8283427c49784fd08f9012e0f38133042e053420e81e706ae407407e823b22f2129c24790e700960ca409982cb11764b741cf86cd0d6e05041d085b712b5050621c900714ae1dc4203876913f20504537421d842e0e720f3c64f009503d666d8e81109a3e62025c14d009607dc07d80f520c503ee0e9880321622bd207ac6b7009607dc0fc814d083a074c40180e1047e437c30587e30422409c09a9059031a03f421e8fe504e60ddc1f887410b5208743ea404b80961c5c401804b0146028407d8356809704c40a688d5049e074c071938502e2012c80690d109da1b3c07a837f116d03d60a681d301c64e140b8804b21a2200c07a8aae8097012c0a688d5049e1f8c27586ec8097053446a824f0fc613ac6bb81d3029a2354127938502e2038c80684ed0d9e03843f184f1084a141c868900109d6038c070821b029a439c46a81d31006107445182190bd60b2c08f88b703ce2a54025810f0f06201449d8e731c3639e47328b411c5d24ee14f8d71137233243088cd4900b3a1c6b88ce08f07043c00283d70f06314c68c884d1add1e0e3388783053e47423c1c9a1138a25d4836885c8d9f10742bb464f830a4e121cad0a7073d0dfe08f8218829b05340e984d6829b129c0a6810106fe0e522fec2e90bc905364fe84a7091e439c51e8a33110a28d40e6864f029a28ec9a6897f26ee1b3c4d1414d93fa22140e690e7147a039c0a689f313aa28bc4d144398872266229ac4c1070910f65a890f10c190e5621e88050bfa0e5221cca17141a283c4f6853513950dfe080880303a60d5c1bf80e101c605c402e80ad0f0610e427c90a4908f25e420388468d9f0c7c3674927921a2a144af48cd804a106c5fe42d385a6237c16688cc85a70b641698980922b26dc9218a789223044402990e2920f281c20088768aa71964341912081b7448c2a980da91ef27f444292ef1475238681f88e1032a23b6145830691c30a34584416198d20584628444b9a9a112c68242f78f9a0bdc09d895c91bb06c45f1920b09fa46820ffc5c90d41002e00581fe81eb002c07a40db8016036a2edc00b0bb5231e005921c86cf002c1b344fb801613ea2a1c00b0a851bbe00586ee916f002c5e148ad8016306243dc00b1ba521be0058edc886f002c21b4865801625ca42dc00b1a611eb600587ac836b002c0da482f80163572413c00b1319209600588b68ff7002c94c40c78016031a3fbc00b21fd) (ReplayFast.packedGroup 6 0x141de85ab1cde3e4c42f8ccc819f055481980cf021a0f1c08d82a31839046e1e389711839043608687d112e2393a086c2a120521c243c0810d1cda3a0c641858d1cc904361508970819f04347398f61019e1e1c1b9410d800a16ac53d8671077a3d52067cfa31f2a3edc2c68cd081870cb4256407b818604340c384a703063f5427a80412002429c03380cf111e0fb411b86bf00f603344d240cf8082030c08d8083021a061c11887f902e6129c0be81831faa13d4277902d2002429c0338339076600c41f480cf02a209d4521846b0d6214ca0a1c7b90286164482541518de209d208dc11b0186043425391030d56223a08dc0c3205a04343c28187008208c43fc84a702fa060c7ea84f52002429c04482f90bb62692086c0c31faa13d481680412002429c88181e723b6029452f8c010486054404186ab02361f242548a4b1216118408681e90572134c4d441e9881626a208dc4d11216426c22d81d88187010408d81e70236437c27a84f109da429c46491031c3e43640208149070605dc0c082310ff202840f4909f018612a422986e683d3052491589d90d7a1acc35f8a5d117207a454a834b185e25ac585827b8cfa27ec6f183d3197a393c33b8f708237200c881804100ce09ec08d91db014a30040a8911b0916020c35e85c1213612a48a7845303b1046e033827b089e090c08d888e84f708c412187f9047e0104033808914be30dc08d90db200213bc27888ab0d7e48ac6ad8803119a106c4e8827b13490d8e8d089d8833f067c7ba4361854236920cfcf6d033e06ea033c38d22060e3427284c109f60d8c008801306c2019c58d90ed09da0e2421985351af60efc7d183e50f8914d61c6930089ff0a7414f819489f70e3487684e5098213ec27f83d51af513fe1c6806689f71394260838d00ce3ed2272c38d085a3912260c38d054a1594881836106c6019c3aa8b5d1fa213b40088389085a13041eb8d0e8983130427283d7189113962d583d71afa33cc5ed82a30e4a46248028d2109be184c1068d4289830f5c6bc449b85321de223ec6e10d2213520cfce4f033e3d8222ece3f1c6e0f2c68241a188fa33ac22e8dcf227e11f4675845d1b9e375c5b181a088fb11f41eb8dd688fb11742ae8dce88bb0f3c6eb824707a233aa224c689097d111640184ed09ee15ba0d0d0a71faa14846ea82430816472a0a0c141034100d68a384d2805f00d4017803b187510f621e836718b910f6639922718a910e609b912283471a0434584be809301240d180e888631b8487e442591aa093a20cc611006e0a8c3ba91e70e5213943e787ea87d70d9c6d0829b1d010f8e5ca86b10f7a08621e1c08306ae2f1a1ddc3c31c6907b601e81ed1e250e06016930686ef028c024419f806e1dd4395870f0e461e34151819f2042126c8144367852e117217fc03d01821a8c83b426581a60c740dd4257803e09ac11541718d26090c0b886950401068e35d8048832310cc30341718b7a0cac13c80152001036e429889105b62c92057c56b2269022e197819106aa022c40081a3015e1acc34081711392036a114c4412685036e04580af0d021afc8738fbb186e2282057c0db011616f413c801f1002068c7dd84ef21ce02bc6c18c37076a2282057c19101b614ac296808b00ba16f413a82bb04f2040c00f8801034613bc873868b097e02bc3c29120815f006c00f80af07d609941cb9300832316f404582751f760b8c21e408ba24e051c045822905c63fe40c842298452022c06d852b0a3e095c17f435d87760d7217fd0e70831095e873805d255e11ac0e582cb0b9227943b787e104ae439c8b6839f25963de451f42578dba45b41cf8f791482102444342298452017406d808b05d609ac2de842521ca0f8c15d87c321ce14ac28f82ff260210c439a42298116017417590e7204a290c17a84708117051c89380db0a5a147c1aa85bd03221804071808b03d2016c10c419184623eb20b8ce491f76064206dd16300bb04dc197805c812b400400a903a80bb017432e880321ce10e402e80e706a9017612b805d012a2ba41aa409580ba095c36f88030bba177c87382290426010c1aa8209012a360c1b388b101b60e04447409584ae08a41aa81d3045a010c109805d1006177c873817106ee1c9c5579027157602541d6888e86ef11941bb86ba8453017412b88030bbe0d5412781d301c611143128abb04520632222c25706aa074c02e824f056e1b7c2ee85df128a048445b92c30aa612fa02ec257100617742ef86df088a060c0b691231b060adc1aa80a1128a0edc35d8a9500ba036a222c257087b200c4eb835484af18dc31a82568873189c55a888e84af0cb487386508003000412b442780021efa210c0010f75107e3468683097d0f8e213926110010f060f491a48317074c854818a8777014429d85588743038c19f438581fe0cfa1c1c1810b450dfe79d8e3b051a3b421bbc04307060ddc60581ab0f220dfc231930086ff078c2f29139070a0dfc45643858dc24c021c1c37703c6010c07080ad0096220a1bbc5d50a5a03a41bb83550c5e17a41bd8c0b0d920dfe1f48d7686ef1794873847086af047c09285828477269c2b88e90836b06d426940d581aa0d5c4018a9881ab03545f3823a86af13ec33f84fe84772a6428f936f0476141217dc7ff00962aaa129c4a70292)) (q (ReplayFast.packedGroup 6 0xf40cec41d2589035e0178027065e03a406b841d13fa268c16d8a3a81af035c8b48c031369035e1e48b0b05b645a2017c2cb03ee011406b82cb03ee08648f08027008a23148d8897e804f0b2c0fb8011005e009c10c820704d20674371854684d300440fb8219040e17dc27b92b1007a004c36f920f0566107c3de865d224106760fb8045059600bc01380d7909e4c02013c56b2602009c23186290c72011401e801301d2152c52e872d033900be01382cb007a07dc00980110bf600bc10785670ad618e45fb916b04d21cc40d481b708d2136c86b80e90a96297439686cb049e4b4c2a08300805f17ec013802f01ae0b2c31f8045007a004c23180e9090e152c52e8a63033b1b2c6bb40d7a60200bc0fb8027008a00f4009801111aa0e641008d77067215241f1402f859607dc10c8205004e011401e80110d661b7c371809901d24c0446a8399070e08046bb90d7074a05ec1f3802f084902662329300805f0d343a380d6804f0b2c0fb802f008a0c8c01e80170026004404c824d055a20d41008d7702ae48dc0ce8219004e081c6ef84b50a7a038c4d5419d8026093401e8045106a35dc1d98201246e055c1568323002e159c316819d07ca038c356881b1355026619186df00ba03a406f8a8d0cb60dd42b0862d0c46035455a809886eb086423d86f72032081a191c56b073d00be1658323005d0676022803d002e004c074907b01be2a3425a8be515520802017d3010d5a037c074402791ea0862012c2831a05001e013802f2002001c0ce856b000e00b4014802f1fa2009470f8d16804b001c01680291a2a18242d584a706fe001c0ce802d005234542d5802f07c23f44013878102220ef46858d0d06f20e341ba83e507ce34443219275023e049440184e1004906760168029005e009c9ad93531a2a3b3c68b400786fe00bc7e88495033a00cc62687551c3e498c01983e1004e18240f78c4f0b560ef4623806b094e1e040038c45071a0dd41f38c4b0c8649d408f81250379129e3e084de833b00bc7e88c3b1c3e067224ac3d5187600bc7e88e1f07a6498a1bfc0df1fa20dfc22f848b8d5a03a21bfc02f0eaa3f42017c02f15ee31dc0148d088123205c1bf9088804b02b4012809107e1121e074805d049911ee27684f90bee25121bfc5610c5901560098019178e0152149c29306fd11be11f8c72812302440de4387870e11641c5444f91fa11bc0f440999aee080404c8864889304ec8aa441b89d61092205c1bb25ea0a5c46b43c78a5618821b9cf770c86247202cc0590ee90db60dd8ecb052e0a04712434f808604ca179c5bd02e217a210ac2150f510ace33f8448823704a408d42b18216236c082c2b30d2e1a4415881051102042a158c10b0566152c34b86910ea60ac410980e905e50ace119834f088a03fc34b810b0d1e1a1434889c1048e09043b6836d1c3e21e498082b321ce075c1248313137e21d21b6d2db26010d3e34b8691020a0ac62b5875282170ac44018abf11aa0d3c1b9847111aa0dcc8768247043e09041a782b10d2e200c55f85970b2a1a3c34286910566134423683b5102a09241b68019153e042c5ea437391aa0ac44018abf0d22091c0f490ed1476271c30885d2869f23541a7888926010d3e12382330d2e23542ca90ed043e482c84993010b2a482c2cb869710061a3c34286910566075c22b881504923ef41a780ff0c1a0fcc8b985c6869703a490b81a0862b1d240e289488563235434b869105620904179c40b10f10ac6876868f0d0a144428e856d056218542bc82b7048e153410f83e924161aec07442b18d1e1a14288851d0ada200c348908f05e50a4e165849b102109ee35a86bd0d8622cc2e24275852a0a4c0ca41e983d2329a11bc0df1105035606a92030bba0d4a0f4c23703d23ccc13a922f046e40dc1238f3484eb09d432382751e6a07a479982131c721454016838f041e3c7c75481f10df20c5474b4275848e08de11b88d5046e35141e890ed1e2908de8298d4483d308dc79a855504ea0e7c27983d71a8a0ef40f44275846e3cd427983d71a8a0f3c80d8f14846f413c46a84f30162090411982451c723ae4784850f07a201dc0ae89ee83d3436c79241e7930e068408b81150e9e32820daca2518e5067e16d89b682fb00ec7e74039807200dc8604175918a0bac0d04173a502054607481ba823703048b7410d91c6121a067c6b709b5030e1f7888e80f7010480090a700f5020e1398c7104ed01ee041807b119201040338fd5227e13bc81980c3019e0e0c0c08231021a046c2b88fdf041a09ea08dc18102da40ac5488cc705620edc877410d961628244d440cfa206020c7ea84f100f613bc81980c3048630dc35589a9186e1ebc269808f03aa223a061c0cf0486030a067c04103cd030e041913f00f6030c3508097019e242424a83d3033d033e49689bb13660bc44cc40c39faa13c45ba408380f6030c25784cf09a212cc02081e71faa44fc80090a700ce090c2779033008232541f680a5010626a40da840a818701ec0618187030601ec7ea84ef2066141c816913f0082400485391031192019c23d90e7021a033c01b802b19060ef463c410d832a06ec08680050b560ef46ce8c6310be37c2086cdf91b4a381c6348df3053e046a067d033019e04347d98e871eea33847e68f9f053a046e0ba858c821b) (q (ReplayFast.packedGroup 6 0x46bc0758673030208fc1728cc70e2e060c0b682cb03962c2c36b867d24ea404c26592fb13562774532876f0ad61d5c8dc92b5061227da071c0e3005200f48d740e3807a00a466380230e2e06040c183c305d608fc11480e3100610e4106848281c7179436b8b0a8047038c0c18177005200f4078846b00520bac01484db0d6a083401140f18c6e18ec01e8a910302060c0bb823f00f6136c3f28b0a81c700a407d80f501c61154078411f8d6a136a071c0fb005211c407180fb807a2a4422c8453005208344cd40f580524442078c20d1329038e0bb81830c761f1a070cc4d11963362065cf491d3612e465740c585120a3c0dd40ad8052074c09780fb0146463a050d15921dd00a605080e301c200a408f804b0f46200c37340a1805221fc050802901c2038c02581d3100602b43738356815b42440c7814d029213ac0a2822b09de437c06540a1809600a440180e101c61b9c1ba406381ea3f22014c1d3031a00a4031847b01ce228c7dd90c300b61bdc07080e30096200c83d8aaf026a416410c80a103f208b43ac8369073e1b144018d4f1105018e01484650981016e83d8576805303c4220802900b614d402fc8d110a9016e014804b018a03c40908441032e03840718803138613cc05684fb067e080c2724029818a016c50b804b018a03c42208197076e017c031805b14ee17940c682db09f600a461183ff14a900a616d810f1e4632b479f8d4d00a600a403786fb0f022e7c8d5405b80b603c4220853480b7017c02d80f10882066c02580c5032e0edc2f280e101c6200c25182d104060e140568b24833707440cd405f947603c402f80e101c6012c0e98803066602b4448405f832e08244dc80f10242065c1db80c50bca3f7c07080e30096074c4018891015a109402f833e81e3018c0c681d320b20e74233405b832e07ec02581d309da016c299934d026a41640f480f116ca3fec29e81cf088629a450689db098617c415a44438886285429d89e08a7b28444ee8a65039a14ee8c091968a67016c22085330a6b012c0e98a37136a29d4508889725fe4b9a299c197076e110402d84ed00c603142f2818d021e128c29986710cde1eca299cf23195a3cfc6a68053005201bc38187cb2331128e43b8999142a173c57e405b818a012c53b80c50096074c02d844120b22c8a02dc0c509da162c0cb85e501c6074c40181e9024213ec27984a3076e200c02d8a95011a3faa251c333067e2df41018209094513ee0f48121032e031407080e303a6200c056833f16fa080c4b3900689e726bc1ff885c89db065c168880301c2038c1018385015a012c06d44e58cca274c16682db13d1065e0c68219214e074c0c680c500c608640cb823f09ca0e6423344e58bca4bfc8b59377054a25fc1d04063818a17940c681d300c6040497f905908664ddc27982c70432065c4bf82a5047e0e867a08f1d07ba3532031c4e50742038c0e980ff0aa2200c0318abd0aed1396233818d04321394090839487430384071880300c60e8486244678096119c996934d09d913ce3f9810101c2038c401806326fe0e8605683a0818b031426044ed92fe07a2062c18d09e613b410c83b70242074c46a832f084a20bc02d8679018a44e48e144ed89e60484025820909da223a279c18d065a0e7a0c6c2b70982074c10b92ff09e6409c071818d04264d34025856b0142140c27d915322020ca411281468a0713d40f444fb8bca2d947fd8905004a02c40da44f789fa43742c244f5920a459a279c1210982083c272c4e509db03840718803015a207c19f44e58096223a040c0811aa513060259300890f3a642438cac89533a547868c9f0aea3c3a243cf410aea3cfa180c4f1060111262439138862f0c5c224444584ea140a045c13701150e0601d8380867b007c19e401d80360072182c2e30889051e45981470b860c12253c6c30cc5078e0f188ac891b2964246449780521bd224ac49b132d107e28f886e88371b7c6fe43e3900619ea1c3c03d0ddd0dd6092882485070a0c14d8d94869b068471e82a31e7d0ce60ca830705022382180c4fd0b7a434a159c9cf1c7d0096586849b004a346213ec49712c909a608a81a0844f14ac6f441f785360a646d2419d88ca0c8a06bc90f05b226da017d2531066234c16d8920804f009c01780e30fd900be06b802f041e0b2c074819d21de42e42ff8fae833b009c16840d7805e083c0138045007a035c122832b01d20b442f28013033a0b2c5e48a871519035e01780270596011401e81f701d2089c06b8233154d035e127842501ae2f9c90184450191089e017820f004e0b2c01e81f7002e0b4487784450d6a1af436185ff04fa270406b822710563a4206bc24f084a4dba017c2cb005e035c18081f70432011401e826911aa1094747839f073235dc09383e722921d1c1a64269a60200bc18080ff01c6035c16581f7043208140138045007a005420e81d706ea09a42f2823306a60acc3fc83390bca3a449bb881885670b2c05a8ae7137224ac159885086eb011401e81f7002e1b841ba824f145a0dfe2758d7686eb04144248a9286730924275824e8603009c01e81f701ae03a43f787e31102106c022803d110223546bb42b3813a304a06bc0d706020914022803d0566038c6de430181ae09140178027008a00f413482b3a1ae0802134c5e5008a) (ReplayFast.packedGroup 6 0xfec2864047808e065414f8c54808f0a741508c848043031c68240199006147c010816d0d0203e434585b3015e052c10b8019072e035460f85492272107a00cc0af042e07a428f80210d0203e434585b30d2a035400c83c316c63fac0db812f0b12011a0dbca2d09ba0ed41d881ab0b020fca0a5c14b01f21fb20b6c14b004203540b680af04c603e43f7416d842e3e04057821703d203e4010826302960f0c95783c71036223a097c0f9029602bc28f882b0b7610dc957402181f2179200cc01901f2035428f929f0172052c0108013015e4d6c5d9841f04c644ec4b44019815e006400981ef072d006610b80f9078603540b680f90a3e151400c814b042e00842d4820f0a0a16f4097416d983e022499a401981f2151400c8b4502da035428f856d0786052c10b81df056a022460f419f89aa135c35a92d681f303e40a580af091615ac98040f98ad6067c07c820f0296070446d820f0ad6085c28f873105e606da0e0c5610ad6188c10b851f15d6236a07cc217015e03e20dbc6e9042e147c5fb8731035e4454181419f8ad6052c4808407105905962d083f081f303e413481e8808f1d148068047049d052e109814b260202bc06f88891765052e0b290d9036e067c2b581650052200c10b80af0a3e471c0e080d50ac62a248b19139213a434c3ca81c90c32052c94391208393409c01487f703ae140c5b282d1166e1e9418e8b6e8383085c057907a836f085c2b5851f22c6083c85c80af20ea067c34690fd0d26090c27a8fe2833f15ac2f241738bc602d42dc830882cb085c0b1c0af026504f65ff846a827706c40d586eb091104be93888c4820307340e18842807300e46cd40ef98c20a2c64940af982a18cc28f83930722200c05780ef11aa040409788dd02764a2425a84af0d021a2c23c83f50a2214142de909d042e083c938821709ea12ec8c9413b8c660adc2f2412f8722040407780af100618cc28f828324260fbc2dd81b1056e34a2080c0af111d03be31985e5015e0e441c980d5040203bc44783ed0486360a077c2b7072603541008563015e200c1c886330a3e25bc0808505206616ec07781a7035e2ffc9a3846a820304041c980d504020adc4b780af10060e44319851f09fa46840db81ab0402085c1078243268e3e0489182c705ad04061c980d5040218cc5949042815f0e441c986330a3e03540808201025e04ec0578b5f0bc217442dc90330912069c0d8938309b502be09780d507260404100845321ce1b8460084db2076069c05786af193504ee30e9042825f04041c88a090c66147c0974101842e158c06a83930a3e040409d8d770c3242b42de9148827718cc2f28101099e0354230845310060e441c986330a3e28b409d813d09fa13dc90981df183d04f681982c48277083c401851f027613f42de9270827718cc89a41018c661a5406a84610726147c10782430202231499a412f8c16209a080d1df1dbd03e606a8cab02460f3c5b18ca081af08f464240a7880e01fe509807f033e22644db82cd01ae277a03fc899088e029c0808a7904b61dbc3ab877100fe299c0978335113207244b081c1147210744ef80f92296069412e813b027a27e44fa8a6e82030404097c1c912c22264487816314f204bc21389b7162629ea0b1c90f00fe299c0e489610ebe26da03fc07f02ca058c33581c9122a179407490650329058e0b28a790db201fc48788990392258453d89b720ca0c740b9832b13f204ec04e816282cb01fc0e4816514f60abc213c90f0392258417289b701d241944ef831d01e606ec19589f882cb243c0e4896111322c4c4db412f83920aba03fc07f020310ac06f8a7280ff01fc0eb844680ff111c08080d114f2096c3b8871b0392258444c845700fe29ec2188bd1091e0594537407f936e04040688a7904b61dbc3a8807f04ba03440e489611132070438e8a6f08ae416417189df01ee27d44fc4101820204bc22d8a3884b7072412d896085bf11a40f441c99132412c2468a7b0096243c51c858f14f2128c5338a1305be1b4c44c81cd103a208452b876f0ee61c543cc87e1039243ac0298426894736fc4ad448da1ce111a098c0290261111e539842b880a22620cfc19f14f10abe07490650341097e158869c81e704ec16c81c3063a03cc12f82af068a1a943538761062d035e06b8bd32095109e36983350c3e10ac22385ef0a16417c29c85cb0f8240143c087b70c961eac2ce842682cb04f40b242fd85fa1cda233ce1518fa39dc37a8e7a888700a47ff44398ab600a441c43ff8c222f2a1e1c521071e4d0211cc6590cae08e21dbc6df0fce204a1d2c0e9180e06821c2c0df111d0dd6195909c86af00a48bc433f8052407219cc1d708ae4632199c0290265035646a80d4860314b45ee42c5918a307a15ac8d5266907260e4879b16f5029e0538846851f4cfc16242899ffe00a46634283874a1234256422b89fa09b4115427d824a07620efc82913ce10040ef41cf8a2a4c520cdd2f304f9065e2a2936e831f116c2114003800636320c6c89723e620fa0c5c30123b10606060916f005203b20bbc1d50b6905b610b874c828b1a6c085869c826b238419c829905050486671829b1a3103ee87487a721c103d601489d681e300a445d40e38052062a070ca2701c1008e07180230e2e43641d7930081c7008c0718029007a))))) (q (q (q (ReplayFast.packedGroup 6 0x19c5ae855d07f60fe41ea8fc687f7035400b86950aba0f5466c43f98162499c1ea8f9687ef0fe448840d5a14e0fd400b817121b201ec7e8806716ba157460283f719f635b46c68c511a6e0a2c8d480d487ef1574853807b16ba301400b869521b23f4403383d3000604ec6b480c718990fd600b869500f615741fa8d1307a6345a1fac55d07ae320c1c0c0170aba0e0434a83d51cfd0e062ae80b116c60e0400b855d21b207848ca83f5049e0f542758e7f094a2104201884287eb0cb400b43818e262d8c87c83d7077a34320e6c8f307ae34cc67b828b1a2505f60e68840807305f41c08038879b485c5b781ba858b0c4c16243cb90060f2a05cc803017100ae401802a8473200c11c43b9900621b20c5c80303150246401809086db200c7ce40f5900603d21b1c803216504264018108829f200c0a743599006120a193c8031ae50c6e401927085f3200c5fe42f19006253216fc8030f290b5e4018a18859b200c96642b790060d620fac803234107ce40191e283df200c86941ad90062b1a0cdc8030abd064e4018a9e82c3200c0c9414990062a220a1c80305f104ee2d580ba80b30a8c02c4113869640d415b410d9a9a0a8c68240fb80321912071c9ab05bd035693181f4812b06047ef40178f16025400b80cf0969005e3c58017019f117c2f24017802e18dc301852b21b22f7458590a70286030e7f880d501f1005e04a852b1cbe477c2e89001002e004c00890a700f6019c86c80c31f4a463c09d40c3815e2c3c29f8822812f38141eb8cf6812b025c5568094812f180c03d80af0f16179422f84650c6e033c04b8160812b043429590d900f6488c2ec80e32002005c00980670f1604ec312862f08b202540a486cb0185033e3019001002e004c03d852b00ce1e2c86c810f01f6033c2ec9223022604ec22c8095027a05260a48a9706c504f62488a2a827714ac5af85d10279044e86c807b0c0603ec067810d83aa06b2067d001002e005400980670f1614ac7c2819b26ba04345af85d11cbe0ecc09d921f07e6069c06740fb85e205b41eb8e050226336204bd145214e12d40b682cd21b2182404b81ef01f60f5c17841ef87ae02ec6898c05159e49f207dc609096a43640b6809703e6019c84480bb01f607bc2d5840b11a507ce1eb88bc83df12d425e831a82c3230420188be81f705b404b80bb0b56248c48d891701f60b5a04bc1611c0a39fc6c48fc7011302c435c404380860a22032c065195e02240f94065812e019463a823f07e90226032824118e901960448caf03e60224657806503de0f341dc8cb919662f648ee84a50bd907be0448caf07a23102044c09707ea01040f78065811232bc03281f3879e32f2032c87f193e0f441e683b9188232e4659898500c9022604480978aba32f2044c10307a60f5c1de8cb9188232cc0188b63196a32fc2d78327193e32fc081887f197a0f3c65783d3077a01ec65c8cb3196e022420c9051037500ce1eb855d0066025c2878cbd016207cc5b5929d24d21cac08780091ea61c1c04f838d02aa0db408a815083e7143c8e0902f188101960f581bb059601941b9870516c632ba032c037052e040c0f98725200a1ca43e7850f07ee019465f86130bae32d421684230fb63242032cb63195e0f3c0328cbc87ef040c6589199048e32f21fac3d718810fbe7a0828d1da90f2e07a83548643097497442c581d20b12178ccf71a8e044c62640fb83860bc407d832107961fd21e2c01904310f0e2438d4c859f0b4c47889cb059e26621d8cd4b0b5635221bac4a91a750dbe23f867486db354c1eb8f6683cb20f4204895483c307840f28103066b16ac03f41e58e8a0f5c68341e18aba393a081c1e11c9a040c7b8855d1e9207941e683b91ed63d5c4c2857d0376169c5e08f7283cb040c7b8855d1e920f446ab4103866a040c0f0821919763a74028836d1c9a145401681f10e561c040028a5f00f6008c7b284ab0375040e0f08e4d0a2a32ec01681f10e561c0419a836d000a083478680411976022452f81e500f63d942948f5123c230441f383d302061e147b541e594be01ec0f2436d879e3d220f0c1e1047e355c2ae83d71ee107860f082411ee107867a482091976144c74e81e1047e355a1b2cf71066b0f5c6ab420b91d60a1a0f1d13903c506060228180828b1b840a240b98172082c29192cc86072f1c1fe42f380521f7a0ccc4f9040a17aa086c10d03322d7c22a903a837321fc70f81b9048a0db2143c36d037306e40d0829d050e388a02cc51900b10b5e2c8840510f9073e28c81ce846f0ba416b856b046d0b5e11b84650c860b3686c84c5046f08dc1668643181604ca166c2370a420d94099423796b608dc3aa8bd7059a019c1f942cd8f162b4a163c87f26ee43b41e242c5a40206ea161c331016a06ea15bc0e9124e068215ace7f1a260f7472b42839cfe345c1ed8e5a84b7099c2fd8019230908ae90281e8843f0ab431f41df811617920e4c37522410706284900b0e7106de0228442805708ac9598278801f3fac091816d0062003c86f81a0801f00ac08a800f1a8634fc56a842900a60fdc20291fd06dd05b60b683d707aa3ce20b6cd4b07a6351a007c3d71e42003c797414b841e0b0a097c4d509ae1ad4956410ba66a2644085851d1552087a07cc9e31c7d035614b827f1b91031e82f923d0f82) (ReplayFast.packedGroup 6 0x19c40814193923e164448d414382860b020c6c52d20fe179a0c4c29303020fac2a7405998ca31fc667805919b5061e142830682db0d9c0fb8e8682d7049c022879081bb017406e416786f6078c01a93708297264c0324149885e40920a2cd1b0516339209ccf191e7a0f746a4413783d20454079410b80ca040c7858f6f03760cdc7af408d811a42da018cd05021603cc2ae816d1fd643440188b5d0342267c6a187b500323532091c2a3034103fe11b907481f70a240c440f381e632842ae8cab07a60ef40918ca919462d8c0188a5f130a32b46528155030e0684032867123fe11ba079c3cf02ba32aa054c05d0c85029e49483088133345468c8ce318760e8c67f405b80ba1b7c34c819b083500d602e805b059621fc17286a109ce1f9c247920708820264924885900b6084402e82e510fe216c269805d006a04dc02d821110fe0ba45e38ce70cba1964890403580ba016c43f809905ca139c3f392072492216c58582110069026602d805d10fe3bd4673865d05d20b1202dc05d0dbe0edc11c85ed11aa1a7406f805a810f08dc0ce405d80ba017e03f84030f1d017604c805f010e1b7c3138b9500ba037c16980a70749026602f86df010e189c5ca805d01be0b3c1a540878bba177c0c9807f120e017404c848f01f61ec404385df0bba064c0a2805f0dbe1a7c0b8830f00fe211c36192f90db60d1c3b5873d014e20fc44688310152167c16c81fb04360e9431b84d9034e06a482382c910d203cc43040fb8bbe17740c9888e813317742ef8193111e17742ef807f0326241c07d80990bba177c03f8847032601740e190790ee21dac38d873d01fe22342cf821b01be03a460381bb02ce42f40b88139208e21a207fc0fb0bba177c03f86db03264be404e816b070a195207dc5dd0bbe064c02e8956813317742ef807f032601743c485dd0bbe01fc0c992f9063a241a02fc6810132017c4da935d1345017e02f80998cba017404c80d3831a2dba04cc05d01a6057c04c875d0ed601fc3c7906b1df5034e04c875d0ed61974341868100ba1ec404380ff00fe063483540998bbe052432c865b0cfe197434186810c921af402e86df0132091c3d880e901fe06340dd80d301f60bdc12e825f040a085c0a54205849618dc26c81a9040a0d8a12fc93711bd092e3d880e90d7a0a1c12582a5047e3c5a04cc65d0d06017404c80e901fe06340dd8249980e102403f40ff81d20f32069c8e901a624f204cc65b0cba192402e824901fe0262124cb6f13da283c07d87cd149a272a123ca1114da27dc49f895f22ae1f344ee825d218603a4132890c81ff017434087b10cb619fc32e8683042e01fc3c78b0b01fe0636188831d127903fe08180ff0b563db207fc409031903ee18b915712b9026635e86df01f6132404c40a181fe028211dc0290d8108ce0b88bf8829b21fc0a6422b805209c20f6c32f079503162e480c483cf008c0f64137826e0e0a0e2c029070d06d60148fac835f04dc81c41ad826e408a01ac0351fbd06460c884be832f0c3c11d40918d7e02420c4d2c1036905f6021837c819341fc064415f838a1d240be831482bb23546aa414591aa28a403f410987c602d202dc87f0561005646a8879048221fc02d80150ec5038e6af8e551f062734751408f80320e7a02dc83508fa17b200ac2410212038c047801504ee13e443f814503ae016a084c8d5011e00544a5887f04ee038c107864304e6057c084907b09e213e40ae415f81c6023c8f08a5081c7023c0af88d511b621fc047801504ee13e42788189046609cc122815f11aa1cdc2df836b035e10ec0714189811e005413b85bf09f2252c43f8188828b023c00a82771296170c43f85bf230a231443f8353048a05120c4c8d5230a4dbc10c415f811e005413b827309e213e443f907b02bb08cc122836a82132314227401582be083c0c485ed02be006c047887f11ea235400d873717de030443f8133003e0054084815c8313057c0478d2c82bf005446a93530bda030443f813302be023c43f88c5078a205c84786e304660914565866082bf030409981e711f5041650583671b3d023e46a85ed10fe057c133808f03ae08cc122887f1db6065a047c5ed10fe057c133808f0a4a458a047c87f0bda023c3708104811f06b42f6822b057a057c1a9808f10fe09147488372811f023c1228247031106b643f85ed15c608ac15e815f04ce081412281ad06a6195c370825e835b091c1228233018206b413c87f904922204163422b90fe17b40af8218820b041426c4197a04a05720afc87f04b64dbc43f8305032e29440aec7ed0455047689d82b7265903563d08872818f0d9c3eb829b1b35014e08e888280670784721400fa66a0e3c00740038aba01ec5ae8033000643642ae807b16ba019c85380d50066014c7e88017018e31141af8c3a818f30140ae8d0b0b56031a0aec5ab0cd6470488b81c080a730147e88d1719f635b46c68c511ab20a748d4933a806703548008013002e19ac853806700f6157486c83d700a600cc0328c691906057c28782ab05da0efc12786c7199616241d9403380a60f5c06a90a70f16019c2ae90d901620e04019850f0df249a4004815d1be5014e1eb80d5214e019c5ae855d21b2040c66e8e071d063e6c058829d00a63e1a06ac0d507ae035485383f5002e1a5486c807b1fa2)) (q (ReplayFast.packedGroup 6 0x4c0422d8d7707ce47b41c5406b824e00a42f6806d00861aec3fb806b1aed01b603685ed0086080431e806d2602010c03685ed040200441c88029008608fc01e8023221a0a240f68177017a10442f2406d80860044047805502ba17946aa846101d2080411f802302ed010e03380118022429c021806d00220844109823d041208b4120808b22b603a40f6839900fe065c46d8fdc811701b426380108087010c008c06d002203a202bce5b02763a0a008c011065e015c556821702f201b412290d704864be4045818122de02f40518609007e04a45768ae502d2047a094c3d507a6097a08fd23f101d00fe01f83d715f1028e106899b023e38a2045c06d00220cbc02b8aad041a085c194824521ae090c068808b1002454c1728a431705022e070851705964be45ef808b097247a414685011d55022e15a813f1aa2396a02bc011065205bc0bc832f00da435c1218057078a17941568fbb0cf22f1c3128207234a009c022899080af004403690d704864be402b818103120f540124083839e07c202bc01100da435c121899100da009c14480eb017a0b3c03487ec8023015c97c808b1fbe0604060815d0022083c09480130462076a009c619010609ec55b401180ae4be40458fdf043206640c080c100da05742988013124a4a6c008824e8027015c97c808b1fbe06040ae85310432066406086a3049e0a24008c011002600ac103408b80ae01b422480e9178e2aac1aa85e5055a057431283c5040e022c1e0818105fe05aa045d1a50146009c022824f224227d42c3405780da08340948057155a175431b80cf0116266a02bc129041a01b402b808f006a06b445482ea80af21fc0948023049e01b497c821f008a060421c8aab00ae44a433e85a503aa04f202bc06d22de02fc0c0804502f6452418186c700ae0fb210fc87f0252008c10b821f00fe4be4137831f073228f2137c24f04e209bc204839910e509c63f1837e84df0e644ff421f90fe01fc08185ab06e104a6074806d80da35541cc8d5500da006410981c511aa04a497c80fb03b70a240b5c027266903ee12583d1004901b60148d5503b605ac0948181094e0fb4104807b008a0e4c3ff82e708ca118446a810f25f2087c137806d01f600941b480b122d2141c5b580fd05b60f24970421fa5f2081c27a84f916b249741eb844a83b704a46aa839303b505de121803d04e10156231845500aa117c371808f05f646cc1c485f9043d0156140845f051e18ac43f86e302ee134407487e30eaa0152147c02301d10a065aa817782ee03a20b9d1df02e509c614487fc838f4be42f281c3069905b627f931281bf023c97c81f7042e09940b680df26ee3a1c7e6820d09723ad20b6d2f903ee2c6412e816d25f2023c51e8441110a23ec0e38271147645d44fe427180fe023c51e86d108aa0b944fe8a3313aa0c7c445834484cb338463482a31905098e058801e84bf36440c08b1484b3117c13341c386ce070a05bc0b70999092e95b84951c4d091e24d83ee840b393c78781ff852e06ea0fbc16d1c7e048c7a040cf811e033a0f2c28725f1078e09a92f8836706cc14082971c5506ce6e2827f1b4102361f3808c82a3301c0a841ab891e07fa073c30f006a24c40738d7e80ab35dc02a86ca82eb41ec84e413f856a0f7c926413b842a386a047c6e121ce05740f282631112137407481a9011e04ec02e913916c614ac1e3801d0bce058416b85bd027e35840ba840720c905d614781748277079409d888900fe439c0d5895b080e06ca0d5c07f080e08e209dc1e51112439c37084dd0356023c0fb80e903c6081403f90a702ba0834203813b180e31a46d28e070cee36d2102c56b16b507de054864116b614841c785f503ea256a047cd550dc205740f28889011e07dc1cf83970a8a090c2b48a3083ef07dc3f69335075e35520fbc3231aa9023e0f2808f1aa907960f2820503ed08e642a889b107e21dc418875f11250816187807f08821b84873840710aa221444d906308a61b54603883111262c0443b41f780fe0794220815d0dc2439c516840710aa221444a889b107e418c24c86d51062291443b41e588be35520f1c24300690636116818c8387368c14d8e8480430d6c01083bb07b2261471d414f829e0c320dace131c36466470c41af931e396a0d1c77f1bd50646346887a82af00a47fe411d84b21f7494a40938812419203ac1e512a5007e64085ab190500760e18019003a2d8c00f83992601007e00c868b0d2a007c00e823f16c6017489c9043130a12040e1854907ce068c32881af180210cc23583a71616399c105401d83864c0402e801f09021a5403a909d0d221a2c34081c308f206bc00c8093023a08b489c83b30b7a179c29588e7073e01b400e819107ce0124551407580ba1a4434a868b0d02070c00f84790032024c08e822d00e9047689c83b3049e14b4853816702c21524473930b023a055a049c3ab0126093c2968826803f017489c84eb0d2a1a44819801f0a5a093a00fc4eb0d2a482c84983b5003e33c481981c300ba12bc0b081b5178e463c714835483871a2c34a869100ba129487384eb0386078c89c920b076a424c009801f200233c4127852d02ce152430c820910c60c6c4bf831306e9078e252805d03c5070e252805d0386078e89c90328387129434a84eb029906762fe80e88337) (ReplayFast.packedGroup 6 0x12d43cf80b2809f0004026c32b016500ee0f5800100760604425403ba5f20004122818103d607dc1b381a105460f5c6a6401d991a31640968c8a8037458c01a8bdc8003000410b820d25f2007400d829f00763fe43a7802680774be400d829f0002007410b820d05ca1d3c01381df05c603a2013cf8f198a12e4753401b8002085c106801b0e9e032a00ec001042e083400d92f90e9e032c14e8daf1bd612e46304001803a211c00d8089020e3fe400d80f502ba07ac00c86f3011203041e286a315ee07c439290050e521d9c3958701049e086c7dd82ed03f6172400880d125f2055412e8203057e047c01381df01e604e4304825b0c8a137c88c81cb0d9a166c08e85370e7e1cf400087510ed60a9c1a483250cda4cc2018c441015e01b200ec0e3003600747fc803101c600747fc80c103d608648f0801104ee190c1cd87ff17a90076071801b003a0064018c20f25f203ec01d81eb0022005428b806d03e21cac0268291053e03cc74c8f4122c20f740878f13006101363be870100ca48e475084e91e2100760718107002207ac10c801d15c603a200ec0e303f60aa4060884701d23f4c087815f03d6004400a86f31f760bb497c85c901a20cec00d825d15ee093c0f8821b0e521c943b3900501020a4407981391ae22dac026804f04aa1d0c39e81a50ed6039c2f289e50cd60c940ad81591a8e00747f640e78c12039c20484de810307ac3798af703e21c9480287290eb601940818d710102013412a873f0e7a1d443b582a70c2e4e4c83582e0820f006c97c874f01f721144ce8f4c81c7006c044d2f9020e068414e8baa806f16ac0e0401b803602248a98ff900224be401b821705960344187825d06520cac07488a3073e4ddc15387510ede03ec4fe40898036004401b83af006e0b94171820d0596006c00880e9065e0ca40a4920500e500de00d822f01c6004497c808922a60bb400a80368113038c00d82890182083c121801125f2005404480a105da00da044d0d7011100de00c874f048600da071c01b00220e7c6aa4037806e0a647c88d67001a3b02044c027132100de75b8f1b001a34f200dc12302e2179409d820d024608bc10b80890b7a425430482e50c62252c49a87370cbe488400d82ed073e1eb43a7824303d600e437981f10e46402409580e3006e467c75d8ebd1912050475f413b8486048c0448019073e048c84a822f011205c42f281eb0072006437981f10e464024099930104ce24d446d82ed0e9e3adc78d919f1a7902260918171155a0222095cd63188612e468f4089848602240918171212a07ac1e285e508b2117c05783991aee080409583e506dd0226091808925f205c484a807f147a4cd42c8829707a233ea044c24302464254057807f25f20224239813882471d3c09192f90276085c0d184b9041a3a9c1518dae827731841518cc482471d3c97c81eb06ce048c3eb40898b563c6c6f68d650112330a094c3c700ba12f2093c2a311d9048618386111dcd00de6f68f8d1d4a00dc4b6411f9f762a8c7fc41199dce34bc4e68e8c821b33dc702800d1b75041e14881fe820b07ac23b9218820306ec1458e8a81f70d041a1810081ef03cc05883b0818b0f2450f40ad873a0bd4957408b908e166c19d804b0052074c19f86f1080e4be48b388770db6022c45788a510ce3cb42f9876f0ed61d5c21092b52296192419088708117074c01486f110c2074c01486f122ce0cfc025889725f200a4796876f0fc203140458857114e186c07b8441045621aa045c32f015a110404540c59e5a1dbc3ab8719173e452c062832f113903c61eb8a80818f17ec1728107067a0db205cc1a701b1028e0f480110341022e0e884c90bda17c416a8ba7035640d2036d2f925220044425406b812203c483d892880c3031c1b383dd0241014e83d9027066604cc030920300d6148c05c80530bd6023c30286b3046901ae030801924064be4007824301f604cc2f58ae3260101862b4800f072e1514813813300c2432c9c2860515c643ec35b83f1130a0054168933480c3090c0078061002a083c16684f52669018609990270666223c0078165075a0ea44b78a8c801f14845ad838f0726085c2b5820f00c2409c099808b001e036c27a81f509fa0b32030cb5b0ad6083c0368243047a006410b8393071e018486b800f005e231441b8409033e0b72007cb5b00da085c29082430726235400781e880c34be421e806100d620c405880a3021a0682051d2f9005e23141b38401055233fc3998d0a81170ccc173832680db085c5ad83930032084c42587fd018201b4813916e80db006410b82130ffa212c5ad88d500da1864107838f01160894363895a8117030402283b901d501b611f8217003205dc425406b823209a2030c10503d1015601a86df06561982021c40911390046035806d00c20bec00880a3008608f486b84571789010e0358061011e004402a85e502ba01b402192f90b5a022a051c06b00c2023c00880550bca0574036804325f2118486b80e90306022e1288aa7052a4cd2035c06102ba01b4021914716aa008c138814c80c301b4008806b01d205ec04587a309c210d4030846b05ca01b403580e90116060c0bd88c70086009c2f69334811701b403580e903062f1c0218011216e17b41f38d7680d701ac01487ff05ce17b40218011038a))) (q (q (ReplayFast.packedGroup 6 0x400e8103050a00fe69a8ee707ba3c0200ed2f910fe000425c801d23d20a1468e83dd1d3d007697c800101960a14746400580160014106821710fe007401f80e1042e0834002800b003a00fc027887f17bd013e10b800b10fe2bdc0f586f303e21cac3be87a9042e21fc005820d097204ac1eb8ea4807f061434a819c803b21fc97c8001003a013c01f83dd00c500fe00080ee803b00fc00e92f915ee21fc0f586f3000207c4395870100b2014425c84ab14fa473202ccaf703e21cac3be800114464cf4538403f90fe07ac97c8001161e2f7c25c8a23028a0f6c0e6400b800a083410b800b21b200fa005c243001500fe97c80011cd2001c01dc4b9000200ec14e8a1a80770004080400b800a4364106821710fe4be4000803b001600fc027805924ca018e61c828b1879016628791d4809f000492d403f8002321c62b403b841a085c43f92f900760004618828b1a6a0f5c780403b90fe4be400084b9028a0f5c1304027811e009c06c86ad034e14bc8428330804f023c295907512ee0bc200ed2f9000207ac6ff84b91b65002e0008c988013023c37f90fc800f0004032829d050a316a002d2f9000e083410b800103d6002497c887f042e00140058011041a00743a792f90002009c14681210231007643f92f9000207ac4a889331dca0f747e084b91d59002e000812703d62c640ca81fd051a0f746744005a5f2001c1068217000207ac00280098486052c0048102800b4be4003887f042e083400081eb000a0d940a580098972378a003c001053e061a002c217041a00140228001045e002486b801d0076055400290d7008a23bc21c801110fe4be400081eb2452223c98087b915620e741bc800b23720b9400384890476020c01f808d0e5604f4383880f016201e404f400b800a10e400892f922d2013c2e7800b1f85013e05688b4807723bc008821701ca24a405e86bd237238a200ec01110fe0cbc06e90b509c60d641754009845e085c1068005002201140008125005200244fa832b003a12c417d814f0d66137200ec217041a0024195800113ea0014014812505d2004443f92f9000207ac26b91690f72124c2e7880f07ae3f2a004c00500520494174843900220114198808f00121a1c3fd87910eaa12bc44f839c801300140148331011e04940878439002221fc0e792f9000207ac85a90870ff606c453f924b13062b344078b6b013a2cda002d2f90002049c0f587d92436065414684b91b55000601d8001003a0004002804103d600ec00482891095002601d8001000a0104007820d0512002201dc243000b00142de800d00010076295801a801b14bc02e9124800b0014000800f007608340c08008801721fc6c2801d1f89002697c84ff0376019408182a309723a82002c0010302001401d820d0002003c43f92f903d63f4404187230e561d2c38080090552002c057800c8017002c000401d9d5e15d466b400b90fe003c0f58fd101064be4151887f001e30c497c82a30e4a4014391874b10fe018c1eb8080801300ec43f8001001e07ac7e880830e4a401439587010012001410692f905d61824005800d12da137c2d58eb4801b06540f58fc315862ce4759400b801e07ac7e880830e4a40141518c3124fa018a004c001036e00ec1718737021e0014117820d10fe4be4000800f03d63f4487880830e461cac804870100b2023c00582ed003a06540278067001a088c7bf8d85001212aa033c3d71505007643f81eb1fa2020c392900525f20a8c618801d00c6003467283ff19e9018e1518db507fe380202cc03b10fe0004171822f01664be4176832b065212d46e68493021a0a8c7628fcb001a362a027c1eb04ca2d2c75a401d9b5236e425c801c80170cc40e987d2800b00ec165800102360014174800b08c20ce4047844100e5002e01d800505c61cdc174810f0002003c0f58067001601640278089065212d40688062811302cc000405980021cdc08d887f25f20a8c0278059065212d4068809680b30cc4045807e8017000401d80670e6e043c08d822f10fe4be400781eb26161ad4361866105da0cac19484b5150e124c03182a30219001601d887f0002003c0f5811b1fa2020c391874b088208bc106830f25f2002c04780e705d60aec15c80fb019a114c00282a318620a8c04488ff0c1e173c5358b01142d001600082a9011e003c0f58fd101061c8c3a592f900b20cc40578d8f1f9a00141ea8fc8800b07541298001001e133c0bf844d01561b2c00240af815e0f5c07140598552000400782ed04d609b402c40cd8552023c000811b10fe4be4007846d14863d64066880105da4ddc02c40fb80ce0002073c87f0002046c22f808f03d628f403f80df8b22037a040c1eb01ce3dfa02cc0591b1e3f340068ec680b3065405780e3001a29247648e88801700ec000822f041a020400582eb08e211ac15c838d14863d64400909724d60cac19486e503b20bf40de83e9111d002e43f8001001e046c00582e524121cdc6e68059065202ca044c96d223214e46d840598c1221fc97c81eb0662124c1768059021a0a8c7e58fc90112362a073cec919c9038e0f58f7f1d923492057c1eb015d03461989187092502be1328ec91d6902262ba8eb0810300ec000900301020bac238846b05760ae41c6843f10020cac19484b48103000408d82e5009e) (ReplayFast.packedGroup 6 0x63c171804d096a0092004c21125f200141068009007a004400586370082023c4cd404180222ab4005403d80020b8c002846508b6002497c8011042200f400581912572239c3f8400b8002002a01ec0010422004424f800b80162a02004c00104224be40028011041a002401e8a8124362c643ec85750162301c6c9403d8c6e46740678a04801300040028465021e0e3497c801104223f44106803b0012009c587852b0d1a209c1f0807108e9009e0008011011100260008011093e0222002c009000a00f414492f9000a08c41218211004e42ec1d7802d8002034c0f0402780120014118824304220ebc3ff8078800b0ebc00080050012084497c804503c2009c14480ed017e01dc022828901d202d405381530d66418c2584027801201141448211000a002497c80e9024a08dc01386a105ce1fec89c81b10391009e00081e1107612142f28963016227aa003c00100ae320a002c3af001203a40048045000e023c13e80270d0e146c10e802d000900ee00080631d0500b621c889f111d009e00490d9001208dc21c8045000e023c07680bf14fe00041089169249648fc4b14007801203a4004800703020e7a003c3af066208bc3338009042210e400384b10049001e0228006801300241d7401b80ca0d74707400b83fa0f7458c400984220024005801b0462090c013821125f2023c02e9165015a370a013c00103c214ac05a907f0bd1006e0008211004e0784005852b0012083497c802d0036370c01d805d01020baa01dc52b003602d42f282ad049a10344fa8309017207ca016c03b011e00b201dc00103c204a4295883b016a461c01d8931092648d40588c7e8077135c39d81a905e1009e005852b00120844106822f004e00ec34a8bdd0fd100ee0948025005b017401b40258002034473f83d71a25002e00092f9042200940f087970012002c1188041014a00b40478035015900b6042883b016a0c2c17789588017000497c8211004a0784023879700120834028802d001500960048211041a4be4121822f1fa200ec0288025006e00744188cd3129e291c01f927480a3000404c8d10807700047e88bb7011e007404c80251062005401f80b11a021824491880710122b0c1328c8518da15cc2e684b6804b00047e8801d013200ec1eb8264802b20c400a80248013000497c80510a5642045dd8211001207840b9916300ef4274069400980020144094852b21022eec108907522ca29fc004913905be492c8fd8e7480e3000498c806f0df61e040888e651cc20f7c6854051a1022eec7eb8211041a4be402884d300e208c460090bf04e501c600081e102da2eec7e88077011e2422028c10f048608bc7e8808b0e6e0144038807781060072038c001021e1cdc0288fd10992007402c807108a209946428c6d18de31ec0df879c803b000400e8d1080e3000404c805901621144293807080a300047e88c811b4638647108d151ce20774028807706a202da045c001011303c458c408380b245a2040c1290bca023c11440798002010408481e080e700045c4406b800201ec1c68d171cca02c41fb849680cf16ac081406380020f5c68a40598002258c3088c851c3a15d4743404f80023a0c0cd8e84807f000413140158162005201bc001006d00ee000802d022a338a01bc0ad1c2a39dc73c8c7d0aea3442016c00119be04540168da4802b000400a402d8aea364a012c0011062098c490401d800230842334015990231f430880d6801702c4418400783ae233c26e40058966023c2574001800a4be400081eb0016001c7ef8019006d001e97c8005001600940088015000e0004121801d003204e413f803e804b00040f5813500320412005c007000a4be400081eb00160794008801503d60094142827f0f490096000802505223b641e78ee0804b00043a78ecc8017002c0088015000a4be40008243004a03cc13f8c96804b4be400280070016004400a8243003a0004012827f1322435c34a907500d63552012c005000e15540f582190016004400a824315ee1c843929005004a1824054816909be15fc0008413147a16447764025a5f20014003800b00220054121801d20ea004400a8200803b00040f58025048e0f74125400ba5f200140f580070002090c12280c303d600e43908725200a4be40008135003a002c83a401d803a07ac0008991052e06cc5fd8dc0800f001497c8001001e001c016803782060a441428ed2805b4be4000800f000a001c082802d0a56011400881eb000a003c01b8218805b000424d8ff4800f07ac002800f0432001c0f5800125f23f7c29581e5008a0044007802d006a00ea016c1eb00024be47ef852b03ca17945ac913903da03a43ff81ef040d001e00292f9000207ac00380f3258209fc14b90d918b5001e0038045002207ac002800f04324be4121802d0a5600de01b80a9007708dc23d824d15562f1c0b083c1040d00de00085e5224a1a340f684a706f500b60f58001037200941eb8246803b09fc14581a0800f07ac00092f90372001406191c10e4a4014003800b8c1249f2003c1eb00024be409a81b9018647043929005005a17943358036800b083410b92f9000a002c00e81e7000d007697c800103d600740f38652803b079c01d92f88017090c002c00b041a085c43f92f90002001400e8065050a325a00ec87f25f2)) (q (ReplayFast.packedGroup 6 0x235400580350006008432186f726e2059c83f86e30019005e8538006802b09d4085400d816a0b0c0a88093124d001e00288d5001600d400180210432001c0088643178e0ab455582070bf60f04022839e800f23540018219000a002c01a884b03ca16f497c802908b2003412682ad08461bcc55c8203003605541bb8007002a093c06389fa802b005c0f24007804601940dd8007093a005200dc00b08be110401a801a80534be446a800b0006212c0f285bd0432001401a8021012200a4017802d063222cc297839b218e0ddc55191e0805f001c1e78204805b4a1418f831d1185006e388801a8043021c002c8d5000a1fb446a8003000a00841aa800b25f200b411f83950882028c2f2820906ea0a841e1402d91aa000c002802106aa002c01788d50006002c01192f9000a00841aa81e9015a48a42f2802d03061112017c4410bca01b2016c8d500060084005824f0fc613ac016402191aa00143f68021047e235497c8005000600bc22080a320ca03dc1d2402f8006002c0f48209015a0dd404780e903420a842f283c28043235400280030fda00bc157400180020082017c001056500b6000845c8053000408b4027800238d2012c0011a09008e0008e32803f000471f40158002391a003c001006500160058003000a001c230801525f200440fc8209003e13d4154818b04ea019408181bb05363d3410a8ea0803f429c00ac0030016001c07a844104324be4008801500da2f5c8548287093e44e45ac85bd1572080c00f82312126300413c401fa5f2004414384250092005e12b8aa30415001e1cf8003000a001c1048133069e0ccc1738289064e050c27a40078016000c1998133008a4be400385e5051205d40164007812a4be2002c00b000603d497c80050882028c00b8007047e43cc15083a1031a034a003c003000d005e00190a7002b004422092f900da45941434005873e000c83d902702664be400580f5000a08b411f820906ea05f40694005800210e4001800b1c6608641ce82b304422504002823114be4834185400b847a002c00180170022005402d88e500ba1b0c2fd805503c50056001800b0486005c002808f0fde00040088bd7000a2e2400892f9011e0e3406d84f507e61b0c87a91650029005e00580030486023c05480230006002c0f6839f0002086409980a9011e005c03e9168802f05c434684a70ef5002e11e800125f2090c0058b890022000c0028017002b007c0fb400b873e000c00a864325f2002c86c80010a5608dc08b883117ba03e42028192802b090c97c80150022000c2f281f7000a007e19a81c2802b0e7c00a82430006007c011c7ef0009007e00a8243000604cc1998439004a06dc3f4401584864be40018015002211842f281c7002207dc00285ab005d00561cf92f90486000c4a38ae3003e005486b8045051204ba00fd16520ea04ba00ac001022e01f40fb8921002a288200ec1370341006e3c78b3500fe3bf485784a10085002e12c89468013000409f8282800f000471f83cf1c69001600080fc80070844001807f25fa000c03f80050022023c51e80070c6e037a003c001011e000c004400580064c0400386ad0009001e000800300fe001c108800b22763082005c001011e00262f2937701363a1a003c0030982001600280e90002000c03f8211000a480400340058422000c97c8005001201d4005831d01a9002e000807f00ce393a004c08f05d2000474885e526ee08447284005801208440028003011e090c17480010bca4ddc7438e5d07ba3462002c0050013000c98040079b4a16ac6d140058002000c03f8211011e08dc2f293771d0a16ac743400380be0024001820d042201ec92482a9000a0f3c0034003842200045c4800900060cb4556800125f2000c004832d041a00447e8800b08be1ee4172802701660ca40f0804f063e0074062400b80160bac1548009041a0e340088fd112b60f8400d807f003b00042d5801f1c3601ac743400b80e600040048003021e4be40088fd1071a08341968aad082a0074025800b14060ca417180b2803b486c3ec8b190b5600f2005c00100960bcc0ab813d179a298473f400980060024011839f0002090c10892f916c600fc0f04009873e0004108800325f20024106800b008a10e466390d9155603ac05e801d006e46e401490d703c200d448189fa8053000406e82f9027a39f463f8e171cfe15d4689401d8d5a4b7435a8e288017017c7e8808f0d5a105c2f282eb003a103c3864009800208440018029009608340988357046e3f4407f9169003a016405d8e82800b00043798c771cb238440d7872e8007000c1088005041a002c1218001002201ec3798009007636941e78d9a8013004401c808f12120022005c003000a01ec00884610486002c55682e300024be410882310466032472984bb00020f3c727400ba5f2001400182430022084403d80390de6083403f800902da16ac005401b800238643998e6280130004081801b0065000e108807300024be40028011001207840018227007f05b419a800a807b000498c806f0aae1c0c3e581b4801700041b08e868007001497c80110012000c2694009842201cc0008211000a0044004800b007636941eb8ce280770924493400b80020844002803b0012117c229807f047216ac01f8d1680130014108800908c2) (q (ReplayFast.packedGroup 3 0xb32005c0030ad60b42000c01f0002009a004c1631095001e00182130016000c0038243001e235407481850011002e0018007002200142b58052800f08f4001801925f2000c002800f11aa07dc1218061004e0f440124005842e000e0018011002e0e7a001c007045a001446a800b006a000c0068015028e22cc9b88c2e802b001446a8021000e08fc11692f9002e003400a845f0016463c01a80030412193435489fb21e50056005918f006a000c048864311660c0403482cf003a0c64879400da5f2001c116800511aa002c01a80030042006c220845f001a4ce43fc84b10926044c00a907f26e1006e003822d000a) (ReplayFast.packedGroup 2 0x35540048007000a000c46a80190016084c3fe820f0182000411880132535000697c8009000600142b588d5001e001c00c800b0426000446c87fd018215a42b1824f178e00aa005c0030032001c0028213109500260018213000a001c001803120f6002400788d500321ff40608569041e000400580a1227a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31088 : (runProg 6 (evenMask 217) (s31088,get4 s31088 0) p31088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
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
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h42 h68 h84 h86 h88 h90 h104 h106
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31088 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5714 u36 36) u96 96) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z2040 40),Z6626,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3061 127),Z7165,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4858 u72 72) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1291,Z5855,Z1291,Z1291⟩,⟨Z2330,(R Z6761 u68 68),Z2330,Z2330⟩,⟨Z3209,Z7289,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z5018 u36 36) u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1491,Z6095,Z1491,Z1491⟩,⟨(R u113 Z2537 113),Z6902,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3357,Z7630,Z3357,Z3357⟩⟩,⟨⟨Z714,(R (R (R Z5514 u42 42) u90 90) u106 106),Z714,Z714⟩,⟨Z1810,Z6346,Z1810,Z1810⟩,⟨(R u113 Z2738 113),Z7028,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3642,Z7759,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4663 u42 42) u106 106) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1046 u22 22),(R Z5748 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2131 u106 106),Z6690,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3097,Z7199,Z3097,Z3097⟩⟩,⟨⟨(R u86 Z281 86),(R Z4890 u72 72),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1307,(R Z5958 u68 68),Z1307,Z1307⟩,⟨Z2364,(R Z6819 u68 68),Z2364,Z2364⟩,⟨Z3228,Z7352,Z3228,Z3228⟩⟩,⟨⟨Z595,(R Z5054 u120 120),Z595,Z595⟩,⟨Z1516,Z6159,Z1516,Z1516⟩,⟨(R u113 Z2570 113),Z6926,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3467,Z7658,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5541 u90 90) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1871,Z6482,Z1871,Z1871⟩,⟨(R u127 Z2846 127),Z7049,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3729,Z7805,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4764 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R (R Z5776 u36 36) u120 120),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2242,(R Z6720 u68 68),Z2242,Z2242⟩,⟨Z3120,Z7237,Z3120,Z3120⟩⟩,⟨⟨(R u65 Z440 65),(R Z4918 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R Z6018 u68 68),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6844 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3256 127),Z7452,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5135 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1627 u24 24),Z6203,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2621 113),Z6974,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3540,Z7687,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5581 u90 90) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1929 38),Z6535,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2955 113),Z7097,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3793,Z7846,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1247,(R Z5836 u120 120),Z1247,Z1247⟩,⟨Z2286,(R Z6738 u68 68),Z2286,Z2286⟩,⟨(R u127 Z3163 127),Z7261,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z486,Z4987,Z486,Z486⟩,⟨(R Z1419 u20 20),Z6059,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u49 Z2511 49),(R Z6883 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3293 127),Z7586,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z689,(R (R (R Z5175 u42 42) u106 106) u120 120),Z689,Z689⟩,⟨(R (R Z1759 u102 102) u106 106),Z6250,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u84 Z2682 84),Z6997,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3593,Z7721,Z3593,Z3593⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5636 u42 42) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,Z6578,Z1977,Z1977⟩,⟨(R Z3012 u106 106),Z7123,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4111 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5729 u96 96) u120 120),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u40 Z2050 40),Z6662,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3071,Z7171,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4864 u36 36) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1295,Z5864,Z1295,Z1295⟩,⟨Z2344,(R Z6783 u68 68),Z2344,Z2344⟩,⟨Z3214,Z7306,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z556 79),Z5035,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1496,Z6106,Z1496,Z1496⟩,⟨(R u49 Z2542 49),Z6907,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,Z7638,Z3412,Z3412⟩⟩,⟨⟨Z718,(R Z5520 u90 90),Z718,Z718⟩,⟨Z1815,Z6414,Z1815,Z1815⟩,⟨(R u113 Z2745 113),Z7032,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3651,Z7763,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4738 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1059 86),(R (R (R Z5761 u36 36) u42 42) u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2191,Z6698,Z2191,Z2191⟩,⟨Z3105,Z7222,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z320 15),(R Z4894 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,(R Z5966 u68 68),Z1341,Z1341⟩,⟨Z2384,(R Z6825 u68 68),Z2384,Z2384⟩,⟨(R u63 Z3235 63),Z7365,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z607,(R (R Z5104 u90 90) u96 96),Z607,Z607⟩,⟨(R u86 Z1534 86),Z6167,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2574 113),Z6945,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3493,Z7665,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5559 u42 42) u90 90) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1911,Z6494,Z1911,Z1911⟩,⟨Z2870,Z7053,Z2870,Z2870⟩,⟨Z3739,Z7810,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4809 u72 72) u87 87),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u86 Z1119 86),(R (R Z5783 u36 36) u120 120),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2261,(R Z6725 u68 68),Z2261,Z2261⟩,⟨Z3124,Z7243,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4968 u90 90) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,(R Z6026 u68 68),Z1393,Z1393⟩,⟨Z2454,(R Z6860 u68 68),Z2454,Z2454⟩,⟨(R u127 Z3261 127),Z7488,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5144 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1631 u24 24),Z6218,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2632 113),Z6979,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3555,Z7694,Z3555,Z3555⟩⟩,⟨⟨(R u15 Z764 15),(R Z5600 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1933 38),Z6547,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2965,Z7105,Z2965,Z2965⟩,⟨Z3799,Z7850,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4842 u42 42) u72 72) u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1260,(R (R Z5841 u42 42) u106 106),Z1260,Z1260⟩,⟨(R Z2290 u106 106),(R Z6746 u68 68),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3175,Z7268,Z3175,Z3175⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z4995 u42 42) u106 106),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u84 Z1440 84),Z6067,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2522 49),Z6888,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3318,Z7596,Z3318,Z3318⟩⟩,⟨⟨Z695,Z5189,Z695,Z695⟩,⟨(R (R Z1763 u102 102) u106 106),Z6278,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u84 Z2689 84),Z7005,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3613,Z7726,Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5652,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2019,Z6591,Z2019,Z2019⟩,⟨(R (R Z3016 u90 90) u106 106),Z7127,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4411 u90 90) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R (R Z5734 u42 42) u96 96) u106 106),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R Z2105 u42 42),Z6670,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3085,Z7178,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z238 65),(R Z4881 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1299,(R Z5870 u120 120),Z1299,Z1299⟩,⟨(R u38 Z2350 38),(R Z6807 u68 68),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3220,Z7330,Z3220,Z3220⟩⟩,⟨⟨Z567,(R (R Z5040 u42 42) u106 106),Z567,Z567⟩,⟨Z1501,Z6130,Z1501,Z1501⟩,⟨(R u49 Z2546 49),Z6912,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3420,Z7642,Z3420,Z3420⟩⟩,⟨⟨Z722,(R Z5528 u90 90),Z722,Z722⟩,⟨Z1852,Z6438,Z1852,Z1852⟩,⟨(R u38 Z2767 38),Z7036,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3703,Z7768,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4744 u42 42) u72 72) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5765 u36 36) u120 120),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2219,Z6706,Z2219,Z2219⟩,⟨Z3110,Z7226,Z3110,Z3110⟩⟩,⟨⟨(R u40 Z366 40),(R Z4900 u72 72),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1363,(R Z5991 u68 68),Z1363,Z1363⟩,⟨(R Z2397 u106 106),(R Z6830 u68 68),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3247 63),Z7394,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z614,(R Z5111 u90 90),Z614,Z614⟩,⟨(R (R Z1549 u90 90) u96 96),Z6186,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2593,Z6966,Z2593,Z2593⟩,⟨Z3500,Z7678,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5566 u42 42) u90 90) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1919 u102 102),Z6514,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2921 49),Z7059,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3760,Z7816,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4816 u36 36) u72 72) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1141,(R (R Z5819 u42 42) u106 106),Z1141,Z1141⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z6729 u68 68),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u63 Z3128 63),Z7247,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z459,(R Z4975 u90 90),Z459,Z459⟩,⟨Z1398,Z6034,Z1398,Z1398⟩,⟨Z2493,(R Z6872 u68 68),Z2493,Z2493⟩,⟨(R u63 Z3266 63),Z7574,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5150 u36 36) u42 42) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6225,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z6984,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3566,Z7702,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z768 15),(R Z5606 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z6558,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R Z2986 u42 42),Z7113,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4847 u72 72),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1280,(R (R Z5846 u42 42) u106 106),Z1280,Z1280⟩,⟨(R Z2294 u106 106),(R Z6751 u68 68),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3195,Z7280,Z3195,Z3195⟩⟩,⟨⟨Z512,(R (R (R Z5005 u42 42) u96 96) u106 106),Z512,Z512⟩,⟨Z1454,Z6079,Z1454,Z1454⟩,⟨(R u113 Z2527 113),Z6893,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,Z7609,Z3324,Z3324⟩⟩,⟨⟨Z704,(R (R (R Z5420 u87 87) u90 90) u96 96),Z704,Z704⟩,⟨(R Z1788 u36 36),Z6290,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2706 49),Z7011,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3618,Z7730,Z3618,Z3618⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z5660 u96 96) u120 120),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2027 u104 104),Z6599,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3025 63),Z7137,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4658 u42 42) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R (R Z5740 u96 96) u120 120),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z2121,Z6682,Z2121,Z2121⟩,⟨Z3093,Z7185,Z3093,Z3093⟩⟩,⟨⟨Z249,(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),Z249,Z249⟩,⟨Z1303,Z5943,Z1303,Z1303⟩,⟨(R u38 Z2357 38),(R Z6815 u68 68),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3224,Z7342,Z3224,Z3224⟩⟩,⟨⟨Z585,Z5050,Z585,Z585⟩,⟨Z1507,Z6146,Z1507,Z1507⟩,⟨(R u49 Z2550 49),Z6916,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3452,Z7649,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R (R Z5535 u42 42) u90 90) u96 96) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1867 u68 68) u104 104),Z6450,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7042,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3719,Z7793,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4754 u72 72) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1111 86),(R (R (R (R Z5771 u36 36) u42 42) u106 106) u120 120),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2237,(R Z6713 u68 68),Z2237,Z2237⟩,⟨Z3114,Z7233,Z3114,Z3114⟩⟩,⟨⟨(R u1 Z420 1),(R Z4910 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1370,(R Z6006 u68 68),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6835 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),Z7429,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z618,(R Z5127 u96 96),Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6195,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),Z6970,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3521,Z7683,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5570 u42 42) u90 90) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z6526,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u113 Z2943 113),Z7077,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3767,Z7842,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4822 u72 72) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),Z5824,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2276,(R Z6733 u68 68),Z2276,Z2276⟩,⟨(R u127 Z3152 127),Z7254,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4980 u96 96),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1406,Z6050,Z1406,Z1406⟩,⟨Z2503,(R Z6879 u68 68),Z2503,Z2503⟩,⟨(R u63 Z3271 63),Z7578,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z679,(R Z5169 u120 120),Z679,Z679⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6231,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6990,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3579,Z7710,Z3579,Z3579⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5630,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u38 Z1941 38),Z6566,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2990 u42 42),Z7117,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4853 u72 72) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1286 u90 90),(R (R (R Z5850 u42 42) u106 106) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2326,(R Z6756 u68 68),Z2326,Z2326⟩,⟨Z3201,Z7285,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z531 15),(R Z5011 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,Z6087,Z1471,Z1471⟩,⟨(R u113 Z2531 113),Z6898,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,Z7626,Z3328,Z3328⟩⟩,⟨⟨Z709,(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),Z709,Z709⟩,⟨Z1798,Z6318,Z1798,Z1798⟩,⟨(R u113 Z2727 113),Z7024,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3633,Z7744,Z3633,Z3633⟩⟩,⟨⟨(R u86 (R u84 Z903 84) 86),(R (R (R Z5690 u42 42) u106 106) u120 120),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z6618,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u127 Z3050 127),Z7150,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4022 u42 42) u72 72) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z951 84),(R (R Z5715 u36 36) u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z6627,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u127 Z3062 127),Z7166,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4860 u36 36) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1292,(R Z5857 u120 120),Z1292,Z1292⟩,⟨Z2338,(R Z6762 u68 68),Z2338,Z2338⟩,⟨Z3210,Z7290,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z550 79),(R Z5019 u36 36),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1492,Z6098,Z1492,Z1492⟩,⟨(R u113 Z2538 113),Z6904,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3359,Z7631,Z3359,Z3359⟩⟩,⟨⟨Z715,(R Z5517 u90 90),Z715,Z715⟩,⟨Z1812,Z6402,Z1812,Z1812⟩,⟨(R u113 Z2739 113),Z7029,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3644,Z7760,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4664 u42 42) u106 106) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1048 u22 22),(R Z5749 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2133 u106 106),Z6691,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3099,Z7215,Z3099,Z3099⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4891 u72 72) u120 120),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1308,(R Z5959 u68 68),Z1308,Z1308⟩,⟨(R u38 Z2368 38),(R Z6821 u68 68),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3229,Z7357,Z3229,Z3229⟩⟩,⟨⟨Z601,(R Z5055 u120 120),Z601,Z601⟩,⟨Z1519,Z6162,Z1519,Z1519⟩,⟨(R u113 Z2571 113),Z6929,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3488,Z7659,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z738 15),(R (R (R (R Z5544 u36 36) u42 42) u90 90) u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u38 Z1873 38),Z6486,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2849 127),Z7050,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3730,Z7806,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4765 u72 72) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5777 u36 36),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2248,(R Z6721 u68 68),Z2248,Z2248⟩,⟨Z3121,Z7238,Z3121,Z3121⟩⟩,⟨⟨(R u65 Z441 65),Z4920,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,(R Z6019 u68 68),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6846 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),Z7464,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),Z5137,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1628 u24 24),Z6210,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2622 113),Z6976,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3542,Z7689,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z761 15),(R Z5583 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1930 38),Z6538,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2956 113),Z7102,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3794,Z7847,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4834 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1248,(R (R Z5838 u42 42) u106 106),Z1248,Z1248⟩,⟨Z2287,(R Z6740 u68 68),Z2287,Z2287⟩,⟨(R u127 Z3164 127),Z7262,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z496,(R Z4988 u120 120),Z496,Z496⟩,⟨(R u84 Z1428 84),Z6062,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2514 49),Z6884,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3296 127),Z7587,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z692,(R (R Z5176 u42 42) u106 106),Z692,Z692⟩,⟨(R (R Z1760 u102 102) u106 106),Z6254,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u84 Z2683 84),Z6998,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3596,Z7723,Z3596,Z3596⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5643,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 Z1978 40),Z6579,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z3013 u90 90),Z7124,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4371 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1000 84),(R Z5730 u96 96),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u40 (R Z2055 u36 36) 40),Z6663,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨Z3073,Z7172,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4865 u36 36) u72 72) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1296,Z5865,Z1296,Z1296⟩,⟨Z2345,(R Z6787 u68 68),Z2345,Z2345⟩,⟨Z3215,Z7321,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5036 u42 42) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1497,Z6110,Z1497,Z1497⟩,⟨(R u49 Z2543 49),Z6908,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3413,Z7639,Z3413,Z3413⟩⟩,⟨⟨Z719,(R (R Z5521 u90 90) u96 96),Z719,Z719⟩,⟨Z1817,Z6418,Z1817,Z1817⟩,⟨Z2753,Z7033,Z2753,Z2753⟩,⟨Z3694,Z7764,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4740 u72 72) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1075 u87 87),(R Z5762 u36 36),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2214,Z6699,Z2214,Z2214⟩,⟨Z3107,Z7223,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4895 u72 72) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1343,(R Z5970 u68 68),Z1343,Z1343⟩,⟨Z2390,(R Z6827 u68 68),Z2390,Z2390⟩,⟨(R u63 Z3237 63),Z7369,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z610,(R (R Z5105 u36 36) u90 90),Z610,Z610⟩,⟨(R u86 Z1535 86),Z6170,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2575 113),Z6959,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3495,Z7666,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z744 79),(R Z5562 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1912,Z6495,Z1912,Z1912⟩,⟨(R u40 Z2871 40),Z7055,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3756,Z7812,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4813 u72 72) u90 90),Z88,Z88⟩,⟨(R u86 Z1121 86),(R Z5784 u36 36),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6726 u68 68),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u63 Z3125 63),Z7244,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4969 u36 36) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,(R Z6027 u68 68),Z1394,Z1394⟩,⟨(R u40 Z2465 40),(R Z6861 u68 68),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3263 127),Z7567,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5145 u96 96) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6219,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z6980,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3557,Z7695,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5601 u42 42) u96 96) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1934 38),Z6551,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2966,Z7106,Z2966,Z2966⟩,⟨Z3800,Z7851,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4843 u72 72),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1273,(R (R Z5842 u42 42) u106 106),Z1273,Z1273⟩,⟨(R Z2291 u106 106),(R Z6747 u68 68),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3177,Z7269,Z3177,Z3177⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z5001,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R (R Z1443 u90 90) u96 96),Z6070,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u49 Z2524 49),Z6889,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,Z7601,Z3319,Z3319⟩⟩,⟨⟨Z697,Z5192,Z697,Z697⟩,⟨Z1765,Z6282,Z1765,Z1765⟩,⟨(R u84 Z2693 84),Z7006,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3614,Z7727,Z3614,Z3614⟩⟩,⟨⟨Z864,(R (R Z5653 u36 36) u96 96),Z864,Z864⟩,⟨Z2022,Z6594,Z2022,Z2022⟩,⟨(R (R Z3017 u90 90) u106 106),Z7134,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4419 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R Z2107 u42 42),Z6671,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3086,Z7179,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4883 u42 42) u72 72) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1300,Z5879,Z1300,Z1300⟩,⟨Z2351,(R Z6808 u68 68),Z2351,Z2351⟩,⟨Z3221,Z7331,Z3221,Z3221⟩⟩,⟨⟨Z579,(R (R Z5041 u42 42) u106 106),Z579,Z579⟩,⟨Z1503,Z6131,Z1503,Z1503⟩,⟨(R u49 Z2547 49),Z6913,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3432,Z7644,Z3432,Z3432⟩⟩,⟨⟨Z723,(R (R Z5529 u90 90) u120 120),Z723,Z723⟩,⟨Z1858,Z6442,Z1858,Z1858⟩,⟨(R Z2775 u22 22),Z7037,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3704,Z7775,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4747 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R Z5768 u36 36) u42 42) u106 106),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2223,Z6707,Z2223,Z2223⟩,⟨Z3111,Z7227,Z3111,Z3111⟩⟩,⟨⟨Z406,(R (R Z4901 u72 72) u120 120),Z406,Z406⟩,⟨Z1364,(R Z5994 u68 68),Z1364,Z1364⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6831 u68 68),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3248 127),Z7396,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z615 u68 68),(R (R Z5112 u90 90) u120 120),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨Z1553,Z6190,Z1553,Z1553⟩,⟨Z2594,Z6967,Z2594,Z2594⟩,⟨Z3505,Z7679,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5567 u42 42) u90 90) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1920 u102 102),Z6519,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2927 49),Z7063,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3762,Z7817,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4818 u72 72) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1142,(R (R (R Z5820 u42 42) u106 106) u120 120),Z1142,Z1142⟩,⟨Z2273,(R Z6730 u68 68),Z2273,Z2273⟩,⟨(R u63 Z3137 63),Z7249,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z471,(R (R Z4976 u90 90) u120 120),Z471,Z471⟩,⟨Z1400,Z6035,Z1400,Z1400⟩,⟨Z2496,(R Z6874 u68 68),Z2496,Z2496⟩,⟨(R u63 Z3268 63),Z7575,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5153 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6226,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,Z6987,Z2645,Z2645⟩,⟨Z3572,Z7703,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z785 79),(R Z5607 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z6559,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨Z2987,Z7114,Z2987,Z2987⟩,Z3842⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R (R Z4849 u36 36) u72 72) u96 96),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1282 u90 90),(R (R (R Z5847 u42 42) u106 106) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,(R Z6752 u68 68),Z2295,Z2295⟩,⟨Z3196,Z7281,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z518 15),(R Z5008 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1455,Z6082,Z1455,Z1455⟩,⟨(R u113 Z2528 113),Z6895,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,Z7611,Z3325,Z3325⟩⟩,⟨⟨Z706,(R (R (R (R Z5424 u42 42) u87 87) u90 90) u106 106),Z706,Z706⟩,⟨(R Z1789 u36 36),Z6298,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2707 49),Z7012,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3619,Z7731,Z3619,Z3619⟩⟩,⟨⟨(R Z888 u20 20),(R (R (R Z5665 u36 36) u42 42) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2028 u104 104),Z6606,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3037 63),Z7143,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4660 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z5743 u96 96),Z1023,Z1023⟩,⟨Z2122,Z6683,Z2122,Z2122⟩,⟨Z3094,Z7186,Z3094,Z3094⟩⟩,⟨⟨(R u38 Z256 38),(R (R (R Z4887 u42 42) u72 72) u106 106),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1304,Z5947,Z1304,Z1304⟩,⟨Z2358,(R Z6816 u68 68),Z2358,Z2358⟩,⟨Z3225,Z7343,Z3225,Z3225⟩⟩,⟨⟨Z588,(R Z5051 u120 120),Z588,Z588⟩,⟨Z1510,Z6150,Z1510,Z1510⟩,⟨(R u49 Z2551 49),Z6919,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,Z7650,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5538 u90 90) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1868 u68 68),Z6454,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u63 Z2815 63),Z7043,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3722,Z7794,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4757 u72 72) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1112 86),(R (R (R Z5772 u36 36) u42 42) u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2238,(R Z6714 u68 68),Z2238,Z2238⟩,⟨Z3116,Z7234,Z3116,Z3116⟩⟩,⟨⟨(R u1 Z426 1),Z4913,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1371,(R Z6007 u68 68),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6836 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),Z7444,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5128 u36 36),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6198,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z6971,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3525,Z7684,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5571 u42 42) u90 90) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z6527,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u113 Z2946 113),Z7078,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3771,Z7843,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1154 u24 24),(R Z5832 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2277,(R Z6735 u68 68),Z2277,Z2277⟩,⟨(R u127 Z3153 127),Z7255,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4981 u36 36),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1407,Z6051,Z1407,Z1407⟩,⟨(R Z2504 u104 104),(R Z6880 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3273 63),Z7583,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z681,(R (R Z5172 u42 42) u106 106),Z681,Z681⟩,⟨Z1712,Z6234,Z1712,Z1712⟩,⟨(R (R Z2672 u20 20) u36 36),Z6991,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3585,Z7711,Z3585,Z3585⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5632 u42 42) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1942 38),Z6567,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2991 u42 42),Z7118,(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4855 u72 72) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1287,(R (R (R Z5851 u42 42) u106 106) u120 120),Z1287,Z1287⟩,⟨Z2327,(R Z6758 u68 68),Z2327,Z2327⟩,⟨Z3202,Z7286,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z5014 u36 36) u42 42) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1478,Z6090,Z1478,Z1478⟩,⟨(R u113 Z2533 113),Z6899,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3351,Z7627,Z3351,Z3351⟩⟩,⟨⟨Z710,(R Z5509 u90 90),Z710,Z710⟩,⟨Z1799,Z6326,Z1799,Z1799⟩,⟨(R u113 Z2731 113),Z7025,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3637,Z7745,Z3637,Z3637⟩⟩,⟨⟨Z917,(R (R Z5692 u42 42) u106 106),Z917,Z917⟩,⟨(R u40 (R u38 Z2034 38) 40),Z6619,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u127 Z3051 127),Z7151,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4024 u42 42) u72 72) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z952 84),(R (R Z5716 u36 36) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z6654,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u127 Z3063 127),Z7168,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R (R Z4861 u36 36) u42 42) u72 72) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1293,(R Z5860 u120 120),Z1293,Z1293⟩,⟨Z2342,(R Z6763 u68 68),Z2342,Z2342⟩,⟨Z3211,Z7291,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5029 u42 42) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1494,Z6099,Z1494,Z1494⟩,⟨(R u113 Z2540 113),Z6905,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3375,Z7632,Z3375,Z3375⟩⟩,⟨⟨Z716,(R (R Z5518 u90 90) u120 120),Z716,Z716⟩,⟨Z1813,Z6406,Z1813,Z1813⟩,⟨(R u113 Z2743 113),Z7030,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3647,Z7761,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4733 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1057 86),(R (R Z5750 u96 96) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2134 u106 106),Z6694,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3100,Z7216,Z3100,Z3100⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4892 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1310,(R Z5962 u68 68),Z1310,Z1310⟩,⟨Z2377,(R Z6823 u68 68),Z2377,Z2377⟩,⟨(R u63 Z3232 63),Z7360,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z603,(R Z5102 u90 90),Z603,Z603⟩,⟨(R Z1524 u22 22),Z6163,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2572 113),Z6931,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3489,Z7662,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5548 u36 36) u90 90) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1874 38),Z6487,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R Z2855 u87 87) u120 120),Z7051,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3732,Z7808,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4767 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5779 u36 36),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2249,(R Z6722 u68 68),Z2249,Z2249⟩,⟨Z3122,Z7240,Z3122,Z3122⟩⟩,⟨⟨(R u65 Z446 65),(R Z4966 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R Z6022 u68 68),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6847 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),Z7485,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5138 u36 36) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1629,Z6211,Z1629,Z1629⟩,⟨(R u113 Z2623 113),Z6977,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3543,Z7692,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5585 u90 90) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1931 38),Z6539,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2958 113),Z7103,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3795,Z7848,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4835 u72 72) u120 120),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1254,(R (R Z5839 u42 42) u106 106),Z1254,Z1254⟩,⟨Z2288,(R Z6744 u68 68),Z2288,Z2288⟩,⟨(R u127 Z3165 127),Z7263,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4989,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u84 Z1429 84),Z6063,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2515 49),Z6885,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7592,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z693,(R (R Z5177 u42 42) u106 106),Z693,Z693⟩,⟨(R Z1761 u102 102),Z6255,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2687,Z6999,Z2687,Z2687⟩,⟨Z3601,Z7724,Z3601,Z3601⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5648,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,Z6587,Z2015,Z2015⟩,⟨(R (R Z3014 u90 90) u106 106),Z7125,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4375 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R Z5732 u42 42) u96 96) u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2083,Z6666,Z2083,Z2083⟩,⟨Z3074,Z7173,Z3074,Z3074⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4876 u42 42) u72 72) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1297,Z5868,Z1297,Z1297⟩,⟨Z2347,(R Z6792 u68 68),Z2347,Z2347⟩,⟨Z3216,Z7322,Z3216,Z3216⟩⟩,⟨⟨Z562,(R (R Z5038 u42 42) u106 106),Z562,Z562⟩,⟨Z1499,Z6118,Z1499,Z1499⟩,⟨(R u49 Z2544 49),Z6909,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,Z7640,Z3417,Z3417⟩⟩,⟨⟨Z720,(R (R Z5522 u36 36) u90 90),Z720,Z720⟩,⟨Z1846,Z6426,Z1846,Z1846⟩,⟨(R u38 Z2756 38),Z7034,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3697,Z7766,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4741 u36 36) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z5763 u36 36),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2217,Z6702,Z2217,Z2217⟩,⟨Z3108,Z7224,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4898 u72 72) u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1355,(R Z5978 u68 68),Z1355,Z1355⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6828 u68 68),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3239 63),Z7390,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z612 u68 68),(R (R (R Z5108 u42 42) u90 90) u106 106),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1536,Z6174,Z1536,Z1536⟩,⟨(R u113 Z2576 113),Z6960,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3496,Z7673,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5563 u90 90) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1913,Z6503,Z1913,Z1913⟩,⟨Z2912,Z7057,Z2912,Z2912⟩,⟨Z3758,Z7813,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4814 u72 72) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1122 86),(R (R Z5817 u42 42) u106 106),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6727 u68 68),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3126 63),Z7245,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4972 u42 42) u90 90) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,Z6030,Z1395,Z1395⟩,⟨Z2477,(R Z6862 u68 68),Z2477,Z2477⟩,⟨Z3264,Z7568,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z657 79),(R Z5146 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6222,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6981,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3560,Z7696,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z766 15),(R Z5604 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z6554,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨Z2972,Z7107,Z2972,Z2972⟩,⟨Z3813,Z7852,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4845 u72 72),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1274,(R (R Z5843 u42 42) u106 106),Z1274,Z1274⟩,⟨(R Z2292 u106 106),(R Z6748 u68 68),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3186,Z7270,Z3186,Z3186⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5002 u36 36) u96 96),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1447,Z6071,Z1447,Z1447⟩,⟨(R u113 Z2525 113),Z6890,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,Z7603,Z3320,Z3320⟩⟩,⟨⟨Z702,(R (R Z5418 u87 87) u90 90),Z702,Z702⟩,⟨(R Z1786 u36 36),Z6286,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2694 u120 120),Z7007,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3615,Z7728,Z3615,Z3615⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R (R Z5656 u42 42) u96 96) u106 106),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z2024 u104 104),Z6595,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3018,Z7135,Z3018,Z3018⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4561 u36 36) u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1011 84),(R (R (R Z5736 u42 42) u96 96) u106 106),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z2108 u42 42),Z6674,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3087,Z7183,Z3087,Z3087⟩⟩,⟨⟨Z244,(R (R (R Z4884 u42 42) u72 72) u106 106),Z244,Z244⟩,⟨Z1301,Z5915,Z1301,Z1301⟩,⟨Z2352,(R Z6813 u68 68),Z2352,Z2352⟩,⟨Z3222,Z7332,Z3222,Z3222⟩⟩,⟨⟨Z580,Z5047,Z580,Z580⟩,⟨Z1504,Z6135,Z1504,Z1504⟩,⟨(R u49 Z2548 49),Z6914,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3434,Z7647,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z726 15),(R Z5531 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1865 u104 104),Z6443,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u86 Z2788 86),Z7040,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3706,Z7785,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4748 u72 72) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1107 86),(R (R (R Z5769 u36 36) u42 42) u106 106),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2224,Z6710,Z2224,Z2224⟩,⟨Z3112,Z7228,Z3112,Z3112⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4902 u72 72) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,(R Z5995 u68 68),Z1366,Z1366⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6833 u68 68),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3249 127),Z7397,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z616 u68 68),(R Z5114 u90 90),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6191,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2595 49),Z6968,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3506,Z7680,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5568 u42 42) u90 90) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1922 u102 102),Z6522,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2932 49),Z7066,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3763,Z7838,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z4819 u42 42) u72 72) u90 90) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1150 u24 24),(R (R Z5822 u42 42) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2274,(R Z6731 u68 68),Z2274,Z2274⟩,⟨(R u63 Z3140 63),Z7252,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z480,(R Z4977 u90 90),Z480,Z480⟩,⟨Z1401,Z6038,Z1401,Z1401⟩,⟨(R Z2501 u104 104),(R Z6876 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3269 63),Z7576,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,(R (R Z5154 u36 36) u120 120),Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6227,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,Z6988,Z2647,Z2647⟩,⟨Z3574,Z7706,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5610 u36 36) u42 42) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 (R u38 Z1939 38) 40),Z6562,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R Z2988 u42 42),Z7115,(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3843⟩⟩,⟨⟨⟨Z194,(R (R Z4851 u72 72) u96 96),Z194,Z194⟩,⟨(R Z1283 u90 90),(R (R Z5848 u42 42) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2300,(R Z6753 u68 68),Z2300,Z2300⟩,⟨Z3199,Z7283,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5009 u96 96) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1465,Z6083,Z1465,Z1465⟩,⟨(R u113 Z2529 113),Z6896,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3326,Z7623,Z3326,Z3326⟩⟩,⟨⟨Z707,(R (R Z5430 u87 87) u90 90),Z707,Z707⟩,⟨Z1796,Z6306,Z1796,Z1796⟩,⟨(R u49 Z2718 49),Z7013,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3620,Z7732,Z3620,Z3620⟩⟩,⟨⟨(R Z889 u22 22),(R Z5671 u36 36),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2029,Z6610,Z2029,Z2029⟩,⟨(R u127 Z3045 127),Z7144,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4661 u42 42) u106 106) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1037,(R Z5746 u96 96),Z1037,Z1037⟩,⟨Z2128,Z6686,Z2128,Z2128⟩,⟨Z3095,Z7187,Z3095,Z3095⟩⟩,⟨⟨(R u38 Z262 38),(R (R (R Z4888 u42 42) u72 72) u106 106),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1305,(R Z5954 u68 68),Z1305,Z1305⟩,⟨(R u38 Z2362 38),(R Z6817 u68 68),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3226,Z7350,Z3226,Z3226⟩⟩,⟨⟨Z590,Z5052,Z590,Z590⟩,⟨Z1512,Z6155,Z1512,Z1512⟩,⟨(R u113 Z2568 113),Z6921,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3458,Z7651,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5539 u90 90) u96 96) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1869 u68 68) u104 104),Z6455,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u63 Z2820 63),Z7045,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3725,Z7795,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4758 u36 36) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1113 86) 88),(R (R (R Z5773 u36 36) u42 42) u106 106),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨Z2240,(R Z6718 u68 68),Z2240,Z2240⟩,⟨Z3118,Z7235,Z3118,Z3118⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4914 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,(R Z6011 u68 68),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6837 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),Z7447,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5131 u42 42) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6199,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2609 49),Z6972,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3536,Z7685,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z757 79),(R Z5573 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z6530,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u113 Z2947 113),Z7095,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3773,Z7844,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4825 u72 72) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1235,Z5833,Z1235,Z1235⟩,⟨Z2278,(R Z6736 u68 68),Z2278,Z2278⟩,⟨(R u127 Z3154 127),Z7256,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4983,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1410,Z6054,Z1410,Z1410⟩,⟨(R Z2505 u104 104),(R Z6881 u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3274 63),Z7584,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z682,(R (R Z5173 u42 42) u106 106),Z682,Z682⟩,⟨(R (R Z1736 u36 36) u42 42),Z6242,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6993,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3589,Z7718,Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5634 u42 42) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1943 38),Z6570,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2992,Z7119,Z2992,Z2992⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1289,(R (R Z5852 u42 42) u106 106),Z1289,Z1289⟩,⟨Z2328,(R Z6759 u68 68),Z2328,Z2328⟩,⟨Z3203,Z7287,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z543 79),(R Z5015 u36 36),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1480,Z6091,Z1480,Z1480⟩,⟨(R u113 Z2534 113),Z6900,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3352,Z7628,Z3352,Z3352⟩⟩,⟨⟨Z712,(R (R Z5510 u90 90) u96 96),Z712,Z712⟩,⟨Z1800,Z6330,Z1800,Z1800⟩,⟨(R u113 Z2732 113),Z7026,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3639,Z7746,Z3639,Z3639⟩⟩,⟨⟨Z934,(R (R (R (R Z5710 u36 36) u42 42) u96 96) u106 106),Z934,Z934⟩,⟨(R u40 Z2038 40),Z6622,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z3056 127),Z7163,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4109 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z969 u87 87),(R (R (R Z5725 u42 42) u96 96) u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z6659,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z3068,Z7170,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4862 u36 36) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1294,(R Z5861 u120 120),Z1294,Z1294⟩,⟨Z2343,(R Z6766 u68 68),Z2343,Z2343⟩,⟨Z3213,Z7292,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z555 79),Z5034,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1495,Z6102,Z1495,Z1495⟩,⟨Z2541,Z6906,Z2541,Z2541⟩,⟨Z3378,Z7633,Z3378,Z3378⟩⟩,⟨⟨Z717,(R Z5519 u90 90),Z717,Z717⟩,⟨Z1814,Z6410,Z1814,Z1814⟩,⟨(R u113 Z2744 113),Z7031,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3649,Z7762,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4737 u72 72) u90 90),Z35,Z35⟩,⟨(R u86 Z1058 86),(R Z5752 u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2189,Z6695,Z2189,Z2189⟩,⟨Z3101,Z7217,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z308 15),(R Z4893 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1311,(R Z5963 u68 68),Z1311,Z1311⟩,⟨Z2378,(R Z6824 u68 68),Z2378,Z2378⟩,⟨(R u63 Z3233 63),Z7361,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z604,(R Z5103 u90 90),Z604,Z604⟩,⟨(R Z1525 u22 22),Z6166,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2573 113),Z6943,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3491,Z7663,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5550 u36 36) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1880 38),Z6490,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2860,Z7052,Z2860,Z2860⟩,⟨Z3735,Z7809,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5781 u36 36),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2252,(R Z6723 u68 68),Z2252,Z2252⟩,⟨Z3123,Z7242,Z3123,Z3123⟩⟩,⟨⟨(R u65 Z447 65),(R Z4967 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,(R Z6023 u68 68),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6853 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),Z7487,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5141 u42 42) u96 96) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1630 u24 24),Z6214,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2624 113),Z6978,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3553,Z7693,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5598 u36 36) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1932 38),Z6546,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2961,Z7104,Z2961,Z2961⟩,⟨Z3797,Z7849,Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z146,(R Z4836 u72 72),Z146,Z146⟩,⟨Z1259,(R (R (R Z5840 u42 42) u106 106) u120 120),Z1259,Z1259⟩,⟨(R Z2289 u106 106),(R Z6745 u68 68),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3166 127),Z7267,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4991 u96 96),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1430,Z6066,Z1430,Z1430⟩,⟨(R u49 Z2518 49),Z6886,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3317,Z7594,Z3317,Z3317⟩⟩,⟨⟨Z694,(R Z5187 u120 120),Z694,Z694⟩,⟨(R Z1762 u106 106),Z6258,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u84 Z2688 84),Z7000,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3602,Z7725,Z3602,Z3602⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5650 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,Z6590,Z2016,Z2016⟩,⟨(R (R Z3015 u90 90) u106 106),Z7126,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4379 u90 90) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z5733 u42 42) u96 96) u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2104 u42 42),Z6667,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3082,Z7177,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4880 u72 72) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1298,(R Z5869 u120 120),Z1298,Z1298⟩,⟨Z2348,(R Z6806 u68 68),Z2348,Z2348⟩,⟨Z3217,Z7327,Z3217,Z3217⟩⟩,⟨⟨Z565,(R (R (R Z5039 u42 42) u106 106) u120 120),Z565,Z565⟩,⟨Z1500,Z6126,Z1500,Z1500⟩,⟨(R u49 Z2545 49),Z6911,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3418,Z7641,Z3418,Z3418⟩⟩,⟨⟨Z721,(R (R (R Z5525 u42 42) u90 90) u106 106),Z721,Z721⟩,⟨Z1847,Z6430,Z1847,Z1847⟩,⟨(R u38 Z2761 38),Z7035,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3699,Z7767,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4743 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5764 u36 36),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2218,Z6703,Z2218,Z2218⟩,⟨Z3109,Z7225,Z3109,Z3109⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4899 u72 72),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1356,(R Z5990 u68 68),Z1356,Z1356⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6829 u68 68),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3242 63),Z7391,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z613 u68 68),(R Z5110 u90 90),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R u86 Z1546 86),Z6182,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2577 113),Z6961,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3498,Z7676,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z747 79),(R Z5565 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1918 u102 102),Z6511,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2920 49),Z7058,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3759,Z7815,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4815 u72 72) u90 90) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u86 Z1127 86),(R (R Z5818 u42 42) u106 106),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2267 u36 36),(R Z6728 u68 68),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u63 Z3127 63),Z7246,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z455,(R Z4973 u90 90),Z455,Z455⟩,⟨Z1397,Z6031,Z1397,Z1397⟩,⟨Z2492,(R Z6870 u68 68),Z2492,Z2492⟩,⟨(R u63 Z3265 63),Z7573,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5147 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6223,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z6982,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3563,Z7701,Z3563,Z3563⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5605 u96 96) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z6555,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨Z2978,Z7108,Z2978,Z2978⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4846 u72 72) u120 120),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1277,(R (R (R Z5844 u42 42) u106 106) u120 120),Z1277,Z1277⟩,⟨Z2293,(R Z6749 u68 68),Z2293,Z2293⟩,⟨Z3194,Z7271,Z3194,Z3194⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z5004 u96 96),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1452,Z6078,Z1452,Z1452⟩,⟨(R u113 Z2526 113),Z6892,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3322,Z7604,Z3322,Z3322⟩⟩,⟨⟨Z703,(R (R Z5419 u87 87) u90 90),Z703,Z703⟩,⟨(R Z1787 u36 36),Z6287,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2700,Z7008,Z2700,Z2700⟩,⟨Z3616,Z7729,Z3616,Z3616⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R Z5659 u96 96),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z2025 u104 104),Z6598,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3024 63),Z7136,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4622 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R (R Z5737 u42 42) u96 96) u106 106),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2109,Z6675,Z2109,Z2109⟩,⟨Z3091,Z7184,Z3091,Z3091⟩⟩,⟨⟨Z247,(R (R (R Z4885 u42 42) u72 72) u106 106),Z247,Z247⟩,⟨Z1302,Z5931,Z1302,Z1302⟩,⟨(R u38 Z2356 38),(R Z6814 u68 68),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3223,Z7338,Z3223,Z3223⟩⟩,⟨⟨Z581,(R Z5048 u120 120),Z581,Z581⟩,⟨Z1506,Z6138,Z1506,Z1506⟩,⟨(R u49 Z2549 49),Z6915,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,Z7648,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5532 u36 36) u90 90) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1866 u68 68) u104 104),Z6446,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u86 Z2797 86),Z7041,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3716,Z7792,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4749 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1109 86),(R (R (R Z5770 u36 36) u42 42) u106 106),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2236,Z6711,Z2236,Z2236⟩,⟨Z3113,Z7230,Z3113,Z3113⟩⟩,⟨⟨(R u1 Z415 1),(R Z4907 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R Z5998 u68 68),Z1369,Z1369⟩,⟨Z2401,(R Z6834 u68 68),Z2401,Z2401⟩,⟨(R u127 Z3250 127),Z7424,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z617 u68 68),(R (R Z5120 u42 42) u106 106),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6194,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),Z6969,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3517,Z7681,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R (R Z5569 u42 42) u90 90) u106 106) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,Z6523,Z1923,Z1923⟩,⟨(R u113 Z2940 113),Z7067,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3765,Z7840,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4820 u72 72) u90 90),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1151 u24 24),Z5823,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2275,(R Z6732 u68 68),Z2275,Z2275⟩,⟨(R u127 Z3151 127),Z7253,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4978 u90 90),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1404,Z6042,Z1404,Z1404⟩,⟨(R Z2502 u104 104),(R Z6877 u68 68),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3270 63),Z7577,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z676,(R (R Z5165 u42 42) u106 106),Z676,Z676⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6230,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6989,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3575,Z7709,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z791 79),(R Z5615 u36 36),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z6563,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R Z2989 u42 42),Z7116,(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1285 u90 90),(R (R Z5849 u42 42) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2319,(R Z6754 u68 68),Z2319,Z2319⟩,⟨Z3200,Z7284,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z524 15),(R Z5010 u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1470,Z6086,Z1470,Z1470⟩,⟨(R u113 Z2530 113),Z6897,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3327,Z7624,Z3327,Z3327⟩⟩,⟨⟨Z708,(R (R (R Z5490 u42 42) u87 87) u106 106),Z708,Z708⟩,⟨Z1797,Z6310,Z1797,Z1797⟩,⟨(R u49 Z2719 49),Z7014,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3632,Z7743,Z3632,Z3632⟩⟩,⟨⟨(R u86 (R u84 Z902 84) 86),(R (R Z5689 u42 42) u106 106),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z6611,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u127 Z3049 127),Z7149,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4662 u42 42) u106 106) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1038,(R (R Z5747 u96 96) u120 120),Z1038,Z1038⟩,⟨(R Z2130 u106 106),Z6687,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3096,Z7190,Z3096,Z3096⟩⟩,⟨⟨(R Z268 u22 22),(R Z4889 u72 72),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1306,(R Z5955 u68 68),Z1306,Z1306⟩,⟨(R u38 Z2363 38),(R Z6818 u68 68),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3227,Z7351,Z3227,Z3227⟩⟩,⟨⟨Z594,Z5053,Z594,Z594⟩,⟨Z1513,Z6158,Z1513,Z1513⟩,⟨(R u113 Z2569 113),Z6922,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3465,Z7655,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5540 u90 90) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1870 u68 68) u104 104),Z6470,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u63 Z2826 63),Z7048,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3726,Z7796,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4761 u42 42) u72 72) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z5775 u36 36),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2241,(R Z6719 u68 68),Z2241,Z2241⟩,⟨Z3119,Z7236,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z437 65),Z4917,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,(R Z6014 u68 68),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6838 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),Z7450,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z630 15),Z5134,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6202,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z6973,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3539,Z7686,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z759 15),(R Z5576 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z6534,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u113 Z2953 113),Z7096,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3774,Z7845,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4827 u72 72) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1236,(R Z5835 u120 120),Z1236,Z1236⟩,⟨Z2285,(R Z6737 u68 68),Z2285,Z2285⟩,⟨(R u127 Z3162 127),Z7257,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4984 u42 42) u106 106),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1413,Z6058,Z1413,Z1413⟩,⟨(R u49 Z2509 49),(R Z6882 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),Z7585,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z688,(R (R Z5174 u42 42) u106 106),Z688,Z688⟩,⟨Z1754,Z6246,Z1754,Z1754⟩,⟨Z2681,Z6996,Z2681,Z2681⟩,⟨Z3591,Z7719,Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5635 u42 42) u106 106) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1944 38),Z6571,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z3002,Z7120,Z3002,Z3002⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4857 u72 72) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1290,Z5853,Z1290,Z1290⟩,⟨Z2329,(R Z6760 u68 68),Z2329,Z2329⟩,⟨Z3208,Z7288,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z544 79),(R Z5017 u36 36),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1490,Z6094,Z1490,Z1490⟩,⟨(R u113 Z2536 113),Z6901,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3355,Z7629,Z3355,Z3355⟩⟩,⟨⟨Z713,(R (R Z5511 u36 36) u90 90),Z713,Z713⟩,⟨Z1808,Z6342,Z1808,Z1808⟩,⟨(R u113 Z2733 113),Z7027,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3641,Z7758,Z3641,Z3641⟩⟩,⟨⟨Z935,(R (R Z5713 u36 36) u96 96),Z935,Z935⟩,⟨(R u40 Z2039 40),Z6623,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z3057 127),Z7164,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31088 ok31088)
