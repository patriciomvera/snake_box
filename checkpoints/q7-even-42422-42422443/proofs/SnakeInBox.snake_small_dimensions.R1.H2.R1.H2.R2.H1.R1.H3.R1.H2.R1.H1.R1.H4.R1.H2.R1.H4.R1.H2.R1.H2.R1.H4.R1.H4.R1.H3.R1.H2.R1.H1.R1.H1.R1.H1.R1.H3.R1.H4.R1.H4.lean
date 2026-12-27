import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s21398 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16644595832) (lf 155653) (lf 155653)) (node (lf 127005875314855) (lf 16376389748) (lf 127005875314855) (lf 127005875314855)) (lf 64327135043605) (lf 13872528070710259417144)) (node (node (lf 11342585993) (lf 138546787221528) (lf 11342585993) (lf 11342585993)) (node (lf 1433647) (lf 8560027917512914272268) (lf 1433647) (lf 1433647)) (lf 139103322218715) (lf 8658034785)) (node (node (lf 14161191059) (lf 123156980039726) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 93469494558756) (lf 102816351084699) (lf 102816351084699)) (lf 7047274567) (lf 3277107)) (node (node (lf 103914386186389) (lf 9150566961834990714964) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663051) (lf 909834881834975280) (lf 1663051) (lf 1663051)) (lf 1657395039200673840) (lf 3178869))) (node (node (node (lf 1597587) (lf 85771570872336) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 738665108900970504) (lf 57727649128487) (lf 57727649128487)) (lf 1098999269653250196) (lf 8255135803)) (node (node (lf 9887580933094851559428) (lf 131951865233436) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62125695688721) (lf 8117450174931155845132) (lf 62125695688721) (lf 62125695688721)) (lf 778319) (lf 3293443)) (node (node (lf 116558702747794) (lf 116560715481146) (lf 116558702747794) (lf 116558702747794)) (node (lf 2072765) (lf 8560118002699601379364) (lf 2072765) (lf 2072765)) (lf 13282160193960349040680) (lf 3342661)) (node (node (lf 778263) (lf 1004392886252634124) (lf 778263) (lf 778263)) (node (lf 51132458688525) (lf 1098999263142838320) (lf 51132458688525) (lf 51132458688525)) (lf 16577880275) (lf 3383707))) (node (node (node (lf 13221568645) (lf 117657408552976) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335525) (lf 882780298319101960) (lf 101716168335525) (lf 101716168335525)) (lf 138003542139091) (lf 16980599029)) (node (node (lf 5301985295) (lf 8264925063722461151272) (lf 5301985295) (lf 5301985295)) (node (lf 93694038668630720082395158) (lf 6567779561946705330196) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 106994141370981130044981282) (lf 3424537)) (node (node (lf 13745439023113) (lf 123159127523406) (lf 13745439023113) (lf 13745439023113)) (node (lf 614467) (lf 134151425392676) (lf 614467) (lf 614467)) (lf 16040943819) (lf 3293523)) (node (node (lf 2214797329) (lf 1004410480183771174) (lf 2214797329) (lf 2214797329)) (node (lf 1695889) (lf 120958896275516) (lf 1695889) (lf 1695889)) (lf 139104664576213) (lf 138551552344088))) (node (node (node (lf 11208417415) (lf 1008892084880637976) (lf 11208417415) (lf 11208417415)) (node (lf 11745452171) (lf 120955406614536) (lf 11745452171) (lf 11745452171)) (lf 51133398294605) (lf 2105595)) (node (node (lf 10035244966473436872712) (lf 963862685006004264) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1515577) (lf 8117414150532183326740) (lf 1515577) (lf 1515577)) (lf 7852597349) (lf 3326245)) (node (node (lf 14698127515) (lf 138553498501216) (lf 14698127515) (lf 14698127515)) (node (lf 12027736546106338197510) (lf 127554489745446) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16175194347) (lf 3195235)) (node (node (lf 1466531) (lf 1004418178241675324) (lf 1466531) (lf 1466531)) (node (lf 133605361344659) (lf 127556905664586) (lf 133605361344659) (lf 133605361344659)) (lf 16712130803) (lf 1008913530592428078)))) (node (node (node (node (lf 1106053) (lf 1008913531397734458) (lf 1106053) (lf 1106053)) (node (lf 6715398561535624495238) (lf 630578717843881992) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 134704470319301) (lf 136905641238713)) (node (node (lf 5033271307) (lf 8264898035527627112476) (lf 5033271307) (lf 5033271307)) (node (lf 91276186993368266130636814) (lf 8560036924712169029644) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 139103053766813) (lf 2105597)) (node (node (lf 14161240211) (lf 8265069182209072152622) (lf 14161240211) (lf 14161240211)) (node (lf 1126003273486450842) (lf 909817289648767012) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16577798375) (lf 3506487)) (node (node (lf 121506840682645) (lf 8265123247394833252438) (lf 121506840682645) (lf 121506840682645)) (node (lf 58829979623499) (lf 1044942872669356080) (lf 58829979623499) (lf 58829979623499)) (lf 1974505) (lf 3424633))) (node (node (node (lf 1409359877) (lf 92368640737296) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061861) (lf 90169080578056) (lf 31339370061861) (lf 31339370061861)) (lf 135804116164807) (lf 16980598971)) (node (node (lf 9887797112474236461060) (lf 981870486714155036) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1466419) (lf 111060070252556) (lf 1466419) (lf 1466419)) (lf 1827023) (lf 3326217)) (node (node (lf 1237015) (lf 131953878499386) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 7453367401470543560740) (lf 516151) (lf 516151)) (lf 15638257833) (lf 3293511)) (node (node (lf 1319055) (lf 14966423564) (lf 1319055) (lf 1319055)) (node (lf 1495245658989821964) (lf 107764488110136) (lf 1495245658989821964) (lf 1495245658989821964)) (lf 16309182643) (lf 878297594512916496))) (node (node (node (lf 13221666949) (lf 136349106503696) (lf 13221666949) (lf 13221666949)) (node (lf 101716168319113) (lf 1098953083654111240) (lf 101716168319113) (lf 101716168319113)) (lf 120410684874907) (lf 17249050845)) (node (node (lf 13892722831) (lf 11274911784) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 8117306064141126238228) (lf 101717107957927) (lf 101717107957927)) (lf 1876163) (lf 3391773)) (node (node (lf 10330428900450345598996) (lf 131955623329876) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1663171) (lf 882796790993518630) (lf 1663171) (lf 1663171)) (lf 2072811) (lf 3359067)) (node (node (lf 1319069) (lf 1004410480452206634) (lf 1319069) (lf 1319069)) (node (lf 1974417) (lf 108864805060676) (lf 1974417) (lf 1974417)) (lf 139104664461525) (lf 10940022812))) (node (node (node (lf 1122313) (lf 11677319192) (lf 1122313) (lf 1122313)) (node (lf 15771984011) (lf 6051198665889813790732) (lf 15771984011) (lf 15771984011)) (lf 68725718605853) (lf 2056439)) (node (node (lf 9731940489) (lf 7822347321140702724136) (lf 9731940489) (lf 9731940489)) (node (lf 12416639145) (lf 108861583835156) (lf 12416639145) (lf 12416639145)) (lf 7852564517) (lf 3375401)) (node (node (lf 14698111115) (lf 8265105215404137693238) (lf 14698111115) (lf 14698111115)) (node (lf 13893165191) (lf 107763548586026) (lf 13893165191) (lf 13893165191)) (lf 16040943823) (lf 3178857)) (node (node (lf 1315106069256880132) (lf 14966882372) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8929206032956583854226) (lf 127558113624156) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16577880279) (lf 13087752250)))) (node (node (node (node (lf 1597573) (lf 954876383787122766) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 6051198663690790535176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 121510330671253) (lf 1121531563521933496)) (node (node (lf 11476787339) (lf 100066027552796) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 909804095509233676) (lf 131403384938639) (lf 131403384938639)) (lf 1008927827197329564) (lf 2105585)) (node (node (lf 15944596496403) (lf 116560447045686) (lf 15944596496403) (lf 15944596496403)) (node (lf 68723570860061) (lf 1098968476816900132) (lf 68723570860061) (lf 68723570860061)) (lf 16040911015) (lf 3522875)) (node (node (lf 8117288054694580748428) (lf 1004392885984198664) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129207314768011) (lf 990902974870536240) (lf 129207314768011) (lf 129207314768011)) (lf 7852679251) (lf 3219847))) (node (node (node (lf 2483134469) (lf 8855193839290336739344) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999397) (lf 747672308155727880) (lf 57728185999397) (lf 57728185999397)) (lf 1108007568553951382) (lf 16846250171)) (node (node (lf 10537279629) (lf 8265096193911231774748) (lf 10537279629) (lf 10537279629)) (node (lf 102816619585683) (lf 9002956940865608237068) (lf 102816619585683) (lf 102816619585683)) (lf 12987084341976450695200) (lf 3457297)) (node (node (lf 5838675991) (lf 14227767372) (lf 5838675991) (lf 5838675991)) (node (lf 17248493729) (lf 7748542328248197529636) (lf 17248493729) (lf 17248493729)) (lf 16712016041) (lf 3391821)) (node (node (lf 1826971) (lf 1004406082002976804) (lf 1826971) (lf 1826971)) (node (lf 13893198023) (lf 8560172059089269456956) (lf 13893198023) (lf 13893198023)) (lf 68727597867109) (lf 927848735286345744))) (node (node (node (lf 2617319431) (lf 1008885487811264528) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468516) (lf 101164197019656) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 9224371956933029675162) (lf 139104664395965)) (node (node (lf 13892706439) (lf 119858042454056) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669479) (lf 93468420816916) (lf 135802102669479) (lf 135802102669479)) (lf 1892547) (lf 3408159)) (node (node (lf 1946378251) (lf 131955757547606) (lf 1946378251) (lf 1946378251)) (node (lf 11953868503918561476612) (lf 7231952430489609371686) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 2072805) (lf 3375457)) (node (node (lf 1843361) (lf 122608700391472) (lf 1843361) (lf 1843361)) (node (lf 120410953392339) (lf 8560235113882099269700) (lf 120410953392339) (lf 120410953392339)) (lf 1117027414004498644) (lf 13087604776))) (node (node (node (lf 22541666164741) (lf 13825064984) (lf 22541666164741) (lf 22541666164741)) (node (lf 12684976269) (lf 6125057699778824273932) (lf 12684976269) (lf 12684976269)) (lf 68725987057741) (lf 2023647)) (node (node (lf 1204243) (lf 9150593959243499175976) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 127553281785876) (lf 1531963) (lf 1531963)) (lf 15638241445) (lf 3244331)) (node (node (lf 33537051025421) (lf 1135023662652096588) (lf 33537051025421) (lf 33537051025421)) (node (lf 1630405) (lf 134151828045866) (lf 1630405) (lf 1630405)) (lf 16040714415) (lf 3285391)) (node (node (lf 1368103) (lf 1004423676470984774) (lf 1368103) (lf 1368103)) (lf 64327672045651) (lf 16577650871) (lf 14362894422)))) (node (node (node (node (lf 1204363) (lf 1008926176385433690) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 81372987424776) (lf 22542605918217) (lf 22542605918217)) (lf 990909030104334484) (lf 8389615731)) (node (node (lf 7453250302387237781643) (lf 116558702215196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130853629116558) (lf 1098955282677366796) (lf 130853629116558) (lf 130853629116558)) (lf 1826911) (lf 3195139)) (node (node (lf 117108525670547) (lf 136351656640566) (lf 117108525670547) (lf 117108525670547)) (node (lf 16980091067) (lf 8117369123332002562084) (lf 16980091067) (lf 16980091067)) (lf 9076870068535266164902) (lf 3178821)) (node (node (lf 8117414157133615890572) (lf 1004410478170505224) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1053962173196812426) (lf 14764703792) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16577896691) (lf 3441021))) (node (node (node (lf 4630814725) (lf 102264245534736) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128457) (lf 8560036922513145774088) (lf 57727649128457) (lf 57727649128457)) (lf 51133398278219) (lf 14020102025499227619420)) (node (node (lf 1140973579) (lf 9298140883638609985564) (lf 1140973579) (lf 1140973579)) (node (lf 1089971177395601554) (lf 8560280119092047478796) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 15101304993) (lf 3277077)) (node (node (lf 12282159239) (lf 16107044940) (lf 12282159239) (lf 12282159239)) (node (lf 17181409440) (lf 9002920925262728740900) (lf 17181409440) (lf 17181409440)) (lf 1958123) (lf 3490127)) (node (node (lf 1318945) (lf 14966620196) (lf 1318945) (lf 1318945)) (node (lf 13893165199) (lf 111063291478076) (lf 13893165199) (lf 13893165199)) (lf 13724918087124272316500) (lf 107212852920344))) (node (node (node (lf 10134560903) (lf 8855446040869469945872) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 8117414143935113560072) (lf 1400875) (lf 1400875)) (lf 53332555817045) (lf 1007735)) (node (node (lf 26939175854089) (lf 138549740404776) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107986675685277862) (lf 9932505108) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1990851) (lf 3195173)) (node (node (lf 85232590957988797898440714) (lf 136354072559706) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 14295801989) (lf 8117414160427787976742) (lf 14295801989) (lf 14295801989)) (lf 7584211047) (lf 3490145)) (node (node (lf 417827) (lf 1004418177570586674) (lf 417827) (lf 417827)) (node (lf 120410819158163) (lf 8560280149878373056580) (lf 120410819158163) (lf 120410819158163)) (lf 8121147479) (lf 878301994572759086))) (node (node (node (lf 9731907719) (lf 16107044888) (lf 9731907719) (lf 9731907719)) (node (lf 1548453) (lf 7453223273088327909388) (lf 1548453) (lf 1548453)) (lf 51132995575837) (lf 8658067577)) (node (node (lf 5570453523) (lf 11677564974) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550600218) (lf 7231871364596804927524) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16443547845) (lf 3244337)) (node (node (lf 51131384569869) (lf 1135026961187029068) (lf 51131384569869) (lf 51131384569869)) (node (lf 1613961) (lf 1044936275599491120) (lf 1613961) (lf 1613961)) (lf 1657395039200723048) (lf 3457393)) (node (node (lf 100617059377319) (lf 1099000918181838922) (lf 100617059377319) (lf 100617059377319)) (lf 64327135158293) (lf 66528306077753) (lf 16107724912))))) (node (node (node (node (node (lf 286725) (lf 16912769148) (lf 286725) (lf 286725)) (node (lf 100617059360903) (lf 5460866824533992112136) (lf 100617059360903) (lf 100617059360903)) (lf 121510330785989) (lf 136905775554745)) (node (node (lf 756683911430455428) (lf 6420223628153316507676) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941189349415) (lf 9002749775282748817420) (lf 26941189349415) (lf 26941189349415)) (lf 123709890977949) (lf 8657969249)) (node (node (lf 12013723795) (lf 131953073193006) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109995) (lf 801730896981262372) (lf 138001260109995) (lf 138001260109995)) (lf 7047274535) (lf 3309875)) (node (node (lf 121506572230805) (lf 9150593983432754987092) (lf 121506572230805) (lf 121506572230805)) (node (lf 50033081294923) (lf 945863679390810160) (lf 50033081294923) (lf 50033081294923)) (lf 16175194345) (lf 3277173))) (node (node (node (lf 7158066364012550996100) (lf 702640711807500304) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 6567779555349635563528) (lf 31338833174537) (lf 31338833174537)) (lf 1761367) (lf 16980599027)) (node (node (lf 81000833945388945089052676) (lf 136349911810076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695639569) (lf 8560172032700990390284) (lf 62125695639569) (lf 62125695639569)) (lf 1843423) (lf 3178761)) (node (node (lf 116558232961156) (lf 117660227125306) (lf 116558232961156) (lf 116558232961156)) (node (lf 16980091037) (lf 7231970443788607258660) (lf 16980091037) (lf 16980091037)) (lf 13282196222757368004648) (lf 3162439)) (node (node (lf 86441664369572614215221262) (lf 1004400582834143244) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132458639373) (lf 8117414167024857743410) (lf 51132458639373) (lf 51132458639373)) (lf 16577880243) (lf 3408255))) (node (node (node (lf 10000375941) (lf 119856431841296) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 9127198728) (lf 92919941079177) (lf 92919941079177)) (lf 121510733439131) (lf 16980599005)) (node (node (lf 9731956875) (lf 9297942731852075089960) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855654) (lf 6936714443421567451156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1892581) (lf 3490073)) (node (node (lf 31337759285257) (lf 136353267253326) (lf 31337759285257) (lf 31337759285257)) (node (lf 680003) (lf 9003001990056021557284) (lf 680003) (lf 680003)) (lf 16846250187) (lf 3342675)) (node (node (lf 6509830169) (lf 1004413778718703654) (lf 6509830169) (lf 6509830169)) (node (lf 15101190289) (lf 127555966140476) (lf 15101190289) (lf 15101190289)) (lf 139104933028069) (lf 878294296783290396))) (node (node (node (lf 13355901063) (lf 1134992876326060056) (lf 13355901063) (lf 13355901063)) (node (lf 15772016811) (lf 127552476479496) (lf 15772016811) (lf 15772016811)) (lf 51133398294557) (lf 2105591)) (node (node (lf 10035244966473436856328) (lf 1008898681950797864) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 66524279136297) (lf 107762072190996) (lf 66524279136297) (lf 66524279136297)) (lf 7047258181) (lf 3162407)) (node (node (lf 12550627475) (lf 136355548954736) (lf 12550627475) (lf 12550627475)) (node (lf 12027736550504384708614) (lf 882798990016774186) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175194343) (lf 3228003)) (node (node (lf 1315106069458231330) (lf 1004411581708681284) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8929206034056162730178) (lf 134153975529546) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16712130791) (lf 1135014320159031342)))) (node (node (node (node (lf 1138821) (lf 1135014320964337722) (lf 1138821) (lf 1138821)) (node (lf 8486322024707362447522) (lf 6936606350433440595976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 117112149942421) (lf 141303956185273)) (node (node (lf 5033385995) (lf 8855193845887406506012) (lf 5033385995) (lf 5033385995)) (node (lf 91277957943850287122137102) (lf 93467883945996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 139103322218709) (lf 17249018097)) (node (node (lf 14161436819) (lf 102266795671606) (lf 14161436819) (lf 14161436819)) (node (lf 1126003273486385306) (lf 11006246948) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 15638257863) (lf 3522871)) (node (node (lf 121506572181645) (lf 9298240000213807661152) (lf 121506572181645) (lf 121506572181645)) (node (lf 50032947060747) (lf 1098986069003108400) (lf 50032947060747) (lf 50032947060747)) (lf 2105585) (lf 3449251))) (node (node (node (lf 2483101701) (lf 6862945479326081286160) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 8117306057544056471560) (lf 26940786647049) (lf 26940786647049)) (lf 118211661586583) (lf 16846315739)) (node (node (lf 9731940491) (lf 1008892084881031196) (lf 9731940491) (lf 9731940491)) (node (lf 32439284424723) (lf 8117477196528920117260) (lf 32439284424723) (lf 32439284424723)) (lf 1843297) (lf 3326221)) (node (node (lf 1677910035) (lf 136351925076026) (lf 1677910035) (lf 1677910035)) (node (lf 516143) (lf 107763145932836) (lf 516143) (lf 516143)) (lf 16712016101) (lf 3162443)) (node (node (lf 1826977) (lf 14966489108) (lf 1826977) (lf 1826977)) (node (lf 1695823) (lf 8560172056890246201400) (lf 1695823) (lf 1695823)) (lf 9224480056519836713138) (lf 10939924496))) (node (node (node (lf 13221798021) (lf 138548129792016) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160357) (lf 6936777487219280986120) (lf 128105521160357) (lf 128105521160357)) (lf 138003407855771) (lf 17249050813)) (node (node (lf 11745222795) (lf 113260972589096) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 8560027921910960783380) (lf 101717107957911) (lf 101717107957911)) (lf 1876131) (lf 3490077)) (node (node (lf 10330428900450345598984) (lf 136353669906516) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1728707) (lf 909818389160394790) (lf 1728707) (lf 1728707)) (lf 16980517093) (lf 3391835)) (node (node (lf 15100813469) (lf 1004413778987139114) (lf 15100813469) (lf 15100813469)) (node (lf 131956429406352) (lf 111063828348996) (lf 131956429406352) (lf 131956429406352)) (lf 9298276040563618513108) (lf 10469531676))) (node (node (node (lf 13745036271623) (lf 12214255640) (lf 13745036271623) (lf 13745036271623)) (node (lf 8633913991695749628042) (lf 666609713886167052) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 53332555767885) (lf 2056431)) (node (node (lf 10805715085) (lf 8855392010868080934952) (lf 10805715085) (lf 10805715085)) (node (lf 16711622839) (lf 111060607123476) (lf 16711622839) (lf 16711622839)) (lf 6778560549) (lf 3408169)) (node (node (lf 14698373275) (lf 8855401025763917086774) (lf 14698373275) (lf 14698373275)) (node (lf 15503909063) (lf 8560172049193664806954) (lf 15503909063) (lf 15503909063)) (lf 16040943791) (lf 3211625)) (node (node (lf 11342749829) (lf 1099000917779185732) (lf 11342749829) (lf 11342749829)) (node (lf 8929206034056095482002) (lf 134155183489116) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16577880247) (lf 1597516)))) (node (node (node (node (lf 1138823) (lf 1008919579315667022) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 6124985639985762959368) (lf 1384489) (lf 1384489)) (lf 134705007206549) (lf 1153058410315186360)) (node (node (lf 13624270987) (lf 102265050841116) (lf 13624270987) (lf 13624270987)) (node (lf 96218677297294) (lf 9395634188) (lf 96218677297294) (lf 96218677297294)) (lf 1135030266232520860) (lf 2105569)) (node (node (lf 46730922074131) (lf 119858981978166) (lf 46730922074131) (lf 46730922074131)) (node (lf 173726931304476) (lf 6936777502612443775012) (lf 173726931304476) (lf 173726931304476)) (lf 16577781959) (lf 3277117)) (node (node (lf 8117414157133615939732) (lf 1004396184519131144) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1053962173398212802) (lf 1044946171204288560) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 7852679219) (lf 3375485))) (node (node (node (lf 4630618117) (lf 9297915697060171284496) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 6789149491433807593480) (lf 57727112224777) (lf 57727112224777)) (lf 1108007568553853078) (lf 16846119099)) (node (node (lf 10537246853) (lf 9150539909450900865052) (lf 10537246853) (lf 10537246853)) (node (lf 133603213598867) (lf 120955675049996) (lf 133603213598867) (lf 133603213598867)) (lf 12987084341976450695200) (lf 3490065)) (node (node (lf 5838921751) (lf 14362001484) (lf 5838921751) (lf 5838921751)) (node (lf 12617973920) (lf 111061680865316) (lf 12617973920) (lf 12617973920)) (lf 9150666052579048063144) (lf 3359055)) (node (node (lf 1237135) (lf 1004410480049553444) (lf 1237135) (lf 1237135)) (node (lf 16040714443) (lf 9002893916859104002108) (lf 16040714443) (lf 16040714443)) (lf 68727597867093) (lf 963877532305375248))) (node (node (node (lf 4764803079) (lf 1134986279256686608) (lf 4764803079) (lf 4764803079)) (node (lf 1044928033423917192) (lf 8560117987306438590472) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 9224371956933029609626) (lf 16980353213)) (node (node (lf 13892968591) (lf 123156577386536) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669463) (lf 846758097833033748) (lf 135802102669463) (lf 135802102669463)) (lf 1990891) (lf 3440927)) (node (node (lf 3959660571) (lf 136353804124246) (lf 3959660571) (lf 3959660571)) (node (lf 11953940561512599404548) (lf 101166210285606) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 138554573144292) (lf 3408225)) (node (node (lf 303139) (lf 122609640030256) (lf 303139) (lf 303139)) (node (lf 133605092925651) (lf 120959433146436) (lf 133605092925651) (lf 133605092925651)) (lf 1135041812513980628) (lf 11677319203))) (node (node (node (lf 22541666230281) (lf 14227767320) (lf 22541666230281) (lf 22541666230281)) (node (lf 1548459) (lf 738667307924226060) (lf 1548459) (lf 1548459)) (lf 53332555702301) (lf 1958111)) (node (node (lf 3422724115) (lf 9298239969427482083368) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 134150351650836) (lf 33539064487979) (lf 33539064487979)) (lf 2007269) (lf 3326251)) (node (node (lf 33537050976269) (lf 981902372551442508) (lf 33537050976269) (lf 33537050976269)) (node (lf 1908935) (lf 882803388063301680) (lf 1908935) (lf 1908935)) (lf 8855513644349823500462) (lf 3375473)) (node (node (lf 30239724216359) (lf 1004418179181199434) (lf 30239724216359) (lf 30239724216359)) (lf 51132995624981) (lf 9150697582724241866934) (lf 15033720928)))) (node (node (node (node (lf 1335435) (lf 1135030264486920288) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 8117233999950018412552) (lf 57727112241189) (lf 57727112241189)) (lf 1098999269653364884) (lf 8389615723)) (node (node (lf 1155085) (lf 117658213859356) (lf 1155085) (lf 1155085)) (node (lf 1071952929991475342) (lf 103363488743436) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 794719) (lf 3219847)) (node (node (lf 117108525670533) (lf 138550679928886) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685107357) (lf 9002812838871671652388) (lf 12685107357) (lf 12685107357)) (lf 1908841) (lf 3195205)) (node (node (lf 221207) (lf 1004418174752014344) (lf 221207) (lf 221207)) (node (lf 8634058124478159274122) (lf 15570108464) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16846332147) (lf 3506557))) (node (node (node (lf 9463472261) (lf 9664299024) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999369) (lf 93467615510536) (lf 57728185999369) (lf 57728185999369)) (lf 104576584825608357357961242) (lf 114852675792889672658288700)) (node (node (lf 1140973575) (lf 95668786282536) (lf 1140973575) (lf 1140973575)) (node (lf 1089973376418857106) (lf 9003001976861882023948) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1153045214564941984) (lf 3293461)) (node (node (lf 14429642887) (lf 16643981388) (lf 14429642887) (lf 14429642887)) (node (lf 17181376672) (lf 115459727441956) (lf 17181376672) (lf 17181376672)) (lf 2056427) (lf 3162451)) (node (node (lf 2214830105) (lf 1004423674189283364) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092016033906830) (lf 9002920938456868274236) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13724936101522781798484) (lf 107214061027352))) (node (node (node (lf 11208302727) (lf 9298167898639304491024) (lf 11208302727) (lf 11208302727)) (node (lf 10994736874783047434250) (lf 107761266884616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 53332555817037) (lf 1007727)) (node (node (lf 26939175837705) (lf 819747496258879528) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107986675685277846) (lf 990873288056373268) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1990819) (lf 3227941)) (node (node (lf 10537361555) (lf 138553095848026) (lf 10537361555) (lf 10537361555)) (node (lf 1026937276495052932) (lf 107763280150566) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7584211023) (lf 3514795)) (node (node (lf 1351843) (lf 14966734898) (lf 1351843) (lf 1351843)) (node (lf 133604958691475) (lf 9003056050843736145988) (lf 133604958691475) (lf 133604958691475)) (lf 8121147447) (lf 107214061273134))) (node (node (node (lf 11342520455) (lf 16643981336) (lf 11342520455) (lf 11342520455)) (node (lf 1351821) (lf 7748371178268217606156) (lf 1351821) (lf 1351821)) (lf 68725718556701) (lf 8658067569)) (node (node (lf 10134659219) (lf 116559910174766) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124557991190806554) (lf 91270471270436) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16443547813) (lf 3309873)) (node (node (lf 85837127537679366701088780) (lf 8265105228598277226574) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15637979273) (lf 882808885621522480) (lf 15637979273) (lf 15637979273)) (lf 1657386792662138928) (lf 3482023)) (node (node (lf 96218610196615) (lf 14966997074) (lf 96218610196615) (lf 96218610196615)) (lf 64327672045637) (lf 70926621024313) (lf 16643981347))))) (node (node (node (node (node (lf 155655) (lf 16913031292) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 6051162634893771505672) (lf 127005875364007) (lf 127005875364007)) (lf 134705007206611) (lf 136905775456441)) (node (node (lf 1138699) (lf 92369446043676) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 747674507178983436) (lf 26941189316623) (lf 26941189316623)) (lf 139103053766869) (lf 17249050873)) (node (node (lf 14161207443) (lf 136351119769646) (lf 14161207443) (lf 14161207443)) (node (lf 846779546229620890) (lf 828752495148138532) (lf 846779546229620890) (lf 846779546229620890)) (lf 6912794663) (lf 3359031)) (node (node (lf 121506572230797) (lf 9298167936022699835476) (lf 121506572230797) (lf 121506572230797)) (node (lf 58829174317131) (lf 13153894448) (lf 58829174317131) (lf 58829174317131)) (lf 1974511) (lf 3309941))) (node (node (node (lf 1089541) (lf 8264843985735028801552) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 6789140484234552836104) (lf 57728185999399) (lf 57728185999399)) (lf 12618104422856248672278) (lf 16980599019)) (node (node (lf 9887797105876965343236) (lf 138548935098396) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1369155862660497448) (lf 9002893890470824935436) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 1827035) (lf 3211529)) (node (node (lf 954848892909928580) (lf 119859250413626) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16980091037) (lf 103365099356196) (lf 16980091037) (lf 16980091037)) (lf 16175145191) (lf 3211591)) (node (node (lf 1319067) (lf 1004410478438940684) (lf 1319067) (lf 1319067)) (node (lf 1495245658989871172) (lf 107764085456946) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 16846315731) (lf 3441023))) (node (node (node (lf 13221601413) (lf 123154966773776) (lf 13221601413) (lf 13221601413)) (node (lf 101716168335497) (lf 990866690986606600) (lf 101716168335497) (lf 101716168335497)) (lf 138003542139035) (lf 16980598973)) (node (node (lf 9731956871) (lf 100066832859176) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 7748371182666264117268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1925349) (lf 3326235)) (node (node (lf 84626873552489231146975240) (lf 138552290541646) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1614019) (lf 9003056033251550101540) (lf 1614019) (lf 1614019)) (lf 15772246187) (lf 3359063)) (node (node (lf 6509830161) (lf 14966636582) (lf 6509830161) (lf 6509830161)) (node (lf 1974497) (lf 134153036005436) (lf 1974497) (lf 1974497)) (lf 139104933028053) (lf 878297595318222876))) (node (node (node (lf 13356032135) (lf 11274616856) (lf 13356032135) (lf 13356032135)) (node (lf 12550758539) (lf 134149546344456) (lf 12550758539) (lf 12550758539)) (lf 68725718605901) (lf 2105583)) (node (node (lf 9731956877) (lf 1116985074618302504) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136281) (lf 8560172037099036901396) (lf 66524279136281) (lf 66524279136281)) (lf 7047258149) (lf 3211559)) (node (node (lf 14698111123) (lf 138554572243056) (lf 14698111123) (lf 14698111123)) (node (lf 14430101703) (lf 11408900138) (lf 14430101703) (lf 14430101703)) (lf 16175194319) (lf 3309923)) (node (node (lf 10773348921001831055364) (lf 1004413780731969604) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8043744303020015894674) (lf 120960372670546) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712130775) (lf 13087719478)))) (node (node (node (node (lf 1204357) (lf 119859854393420) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 76974940848136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 134704470319253) (lf 1153058410315284712)) (node (node (lf 5033517067) (lf 9297915703657241051164) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943849737030778894) (lf 846753699786522636) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 139103322218653) (lf 17249018081)) (node (node (lf 7748434236364146507923) (lf 12214435894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126002723126591642) (lf 990882084149395492) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15638257831) (lf 3359035)) (node (node (lf 121508719730837) (lf 9298276037806919712880) (lf 121508719730837) (lf 121508719730837)) (node (lf 58829040082955) (lf 13288128560) (lf 58829040082955) (lf 58829040082955)) (lf 1990771) (lf 3506553))) (node (node (node (lf 4630585349) (lf 7822176171160722800656) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128485) (lf 8560027915313891016712) (lf 57727649128485) (lf 57727649128485)) (lf 1108007568553951430) (lf 16846315707)) (node (node (lf 10537246859) (lf 1134992876326453276) (lf 10537246859) (lf 10537246859)) (node (lf 11289920813158002606098) (lf 9002920912068589207564) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1585337444088922204) (lf 3375377)) (node (node (lf 1677910023) (lf 138550948364346) (lf 1677910023) (lf 1677910023)) (node (lf 12685090977) (lf 8117450188125295378468) (lf 12685090977) (lf 12685090977)) (lf 16712081641) (lf 3260747)) (node (node (lf 1269911) (lf 122606552743972) (lf 1269911) (lf 1269911)) (node (lf 12322920488879339945998) (lf 127555697705016) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 2007157) (lf 13087408144))) (node (node (node (lf 7231862348606289805445) (lf 8264961079325340647440) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128105521160329) (lf 9002812823478508863496) (lf 128105521160329) (lf 128105521160329)) (lf 9224371956933029675210) (lf 16980549853)) (node (node (lf 13892706443) (lf 116559507521576) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669491) (lf 9002749779680795328532) (lf 135802102669491) (lf 135802102669491)) (lf 1925351) (lf 3522845)) (node (node (lf 10330428900450345582600) (lf 138552693194836) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1613893) (lf 11140464678) (lf 1613893) (lf 1613893)) (lf 1974501) (lf 3490139)) (node (node (lf 1319057) (lf 1004418177033715754) (lf 1319057) (lf 1319057)) (node (lf 1728595) (lf 8560199085085080240196) (lf 1728595) (lf 1728595)) (lf 1135043461982863588) (lf 13087506460))) (node (node (node (lf 13745036271621) (lf 12482723864) (lf 13745036271621) (lf 13745036271621)) (node (lf 12684976293) (lf 7231790286609372577804) (lf 12684976293) (lf 12684976293)) (lf 68725987057749) (lf 2056415)) (node (node (lf 10805715081) (lf 9298113868637915480104) (lf 10805715081) (lf 10805715081)) (node (lf 16711622825) (lf 115458653700116) (lf 16711622825) (lf 16711622825)) (lf 1908965) (lf 3424553)) (node (node (lf 8043618171440365453450) (lf 981901273039798348) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14430036103) (lf 8117477213021594533930) (lf 14430036103) (lf 14430036103)) (lf 16040911055) (lf 3309929)) (node (node (lf 15369314469) (lf 1004413780866187334) (lf 15369314469) (lf 15369314469)) (node (lf 1744981) (lf 134155988795496) (lf 1744981) (lf 1744981)) (lf 16577781975) (lf 13826023502)))) (node (node (node (node (lf 1204359) (lf 1135020368882270286) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 666607514862911496) (lf 26940786663461) (lf 26940786663461)) (lf 134704470204565) (lf 1153058410180968632)) (node (node (lf 13624369291) (lf 10469605404) (lf 13624369291) (lf 13624369291)) (node (lf 130853629149350) (lf 990868890009862156) (lf 130853629149350) (lf 130853629149350)) (lf 1135028616763703452) (lf 3162371)) (node (node (lf 46731190542357) (lf 123157516910646) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548475) (lf 7453286336677250744356) (lf 1548475) (lf 1548475)) (lf 16577781927) (lf 3350935)) (node (node (lf 8117414157133615939724) (lf 122604673695752) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 981897982089117834) (lf 1098989367538040880) (lf 981897982089117834) (lf 981897982089117834)) (lf 8255332435) (lf 3391869))) (node (node (node (lf 2483200005) (lf 95667175669776) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061833) (lf 6936723444023752441864) (lf 31339370061833) (lf 31339370061833)) (lf 9076798001593970114710) (lf 9298289549712696230074)) (node (node (lf 702640716170477700) (lf 9298113862040845713436) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 837769598262853778) (lf 127552744914956) (lf 837769598262853778) (lf 837769598262853778)) (lf 1585337444088922144) (lf 3522833)) (node (node (lf 12282159251) (lf 14630469708) (lf 12282159251) (lf 12282159251)) (node (lf 17181409464) (lf 8117477209723059650596) (lf 17181409464) (lf 17181409464)) (lf 8255266891) (lf 3408207)) (node (node (lf 1826959) (lf 1004413778584485924) (lf 1826959) (lf 1826959)) (node (lf 13893197967) (lf 108864268189756) (lf 13893197967) (lf 13893197967)) (lf 68727329300565) (lf 1008913528579162128))) (node (node (node (lf 4765048839) (lf 8265123208911926280208) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468488) (lf 7231970428395444469768) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 9224371956382669815962) (lf 9445872513900345000124)) (node (node (lf 7600842263877932630150) (lf 131952670539816) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135801968418983) (lf 882786895388868628) (lf 135801968418983) (lf 135801968418983)) (lf 1925315) (lf 3490079)) (node (node (lf 6107144219) (lf 138552827412566) (lf 6107144219) (lf 6107144219)) (node (lf 11953940565910645915652) (lf 8560118003799113007142) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1957999) (lf 3440993)) (node (node (lf 319523) (lf 1826864) (lf 319523) (lf 319523)) (node (lf 118211795902611) (lf 127556503011396) (lf 118211795902611) (lf 118211795902611)) (lf 1135043461982748884) (lf 11678277678))) (node (node (node (lf 9740061023700435124228) (lf 14362001432) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400973) (lf 6567779557548658819084) (lf 1400973) (lf 1400973)) (lf 68725987057693) (lf 1153058960071049438)) (node (node (lf 5570207763) (lf 100067235512366) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487963) (lf 747687701318516772) (lf 33539064487963) (lf 33539064487963)) (lf 1876165) (lf 3359023)) (node (node (lf 51129237020685) (lf 1008926169741606988) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630345) (lf 11945787440) (lf 1630345) (lf 1630345)) (lf 1974385) (lf 3408241)) (node (node (lf 88859811084653856798556166) (lf 14966931530) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 64327135158341) (lf 2039929) (lf 15033983072)))) (node (node (node (node (lf 1597579) (lf 9663873040) (lf 1597579) (lf 1597579)) (node (lf 31339370061863) (lf 9002677715489687502856) (lf 31339370061863) (lf 31339370061863)) (lf 1098995421161226388) (lf 8389615707)) (node (node (lf 42332338626565) (lf 119857237147676) (lf 42332338626565) (lf 42332338626565)) (node (lf 26941189333009) (lf 8117414146134136815628) (lf 26941189333009) (lf 26941189333009)) (lf 778331) (lf 3260675)) (node (node (lf 85771907383428) (lf 12482871354) (lf 85771907383428) (lf 85771907383428)) (node (lf 139100906021021) (lf 7231952429390097743908) (lf 139100906021021) (lf 139100906021021)) (lf 66528037642281) (lf 3260741)) (node (node (lf 221199) (lf 14966390792) (lf 221199) (lf 221199)) (node (lf 51132458688581) (lf 16375513136) (lf 51132458688581) (lf 51132458688581)) (lf 16443662547) (lf 3539325))) (node (node (node (lf 10000343173) (lf 113259361976336) (lf 10000343173) (lf 10000343173)) (node (lf 89462576903014139050622984) (lf 801715503818473480) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 104576584825608357357895706) (lf 14020102025499227422780)) (node (node (lf 3154255887) (lf 6862972514117985091624) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 6125057704176870785044) (lf 1499191) (lf 1499191)) (lf 942181) (lf 3326229)) (node (node (lf 14429905047) (lf 16912449612) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 120957285662756) (lf 565315) (lf 565315)) (lf 1925323) (lf 3195219)) (node (node (lf 2214830097) (lf 1099000915631702052) (lf 2214830097) (lf 2214830097)) (node (lf 1843407) (lf 115461338054716) (lf 1843407) (lf 1843407)) (lf 139104933028083) (lf 1597464))) (node (node (node (lf 11208351879) (lf 10469212184) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 8117450172732132589576) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 68725987057755) (lf 974959)) (node (node (lf 10035172900632860393480) (lf 837761894768394280) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1107986675685179542) (lf 1098959680723877908) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 8929278100447367282850) (lf 3260709)) (node (node (lf 10537361547) (lf 131956428636256) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 8560172046994641551398) (lf 1630279) (lf 1630279)) (lf 7584210991) (lf 3539297)) (node (node (lf 1368227) (lf 14966784056) (lf 1368227) (lf 1368227)) (node (lf 133605361377491) (lf 120959567364166) (lf 133605361377491) (lf 133605361377491)) (lf 7986798647) (lf 927848737299611694))) (node (node (node (lf 9731907717) (lf 16912449560) (lf 9731907717) (lf 9731907717)) (node (lf 1548429) (lf 90169349013516) (lf 1548429) (lf 1548429)) (lf 68725718491165) (lf 8658067553)) (node (node (lf 10403094675) (lf 117659421818926) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648939) (lf 8117315080136474017828) (lf 103916399648939) (lf 103916399648939)) (lf 15369543845) (lf 3162419)) (node (node (lf 85837127663781805736280084) (lf 8265123242996786741326) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1908873) (lf 12616958000) (lf 1908873) (lf 1908873)) (lf 1657395039200722992) (lf 3506545)) (node (node (lf 127005338443943) (lf 14967079004) (lf 127005338443943) (lf 127005338443943)) (lf 51132995510293) (lf 13872528070710259515496) (lf 16644333688))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 981891933633462330) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 6124949611188743929864) (lf 127005875298439) (lf 127005875298439)) (lf 121510330785941) (lf 141303956283577)) (node (node (lf 2885787659) (lf 756690504405811228) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810471) (lf 91268860657676) (lf 61026049810471) (lf 61026049810471)) (lf 121510733455517) (lf 17249050849)) (node (node (lf 12013756563) (lf 138550143057966) (lf 12013756563) (lf 12013756563)) (node (lf 1126003273486450858) (lf 882795691481890852) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 16040927463) (lf 3424567)) (node (node (lf 121508719730843) (lf 9298276022413756923988) (lf 121508719730843) (lf 121508719730843)) (node (lf 43435877294091) (lf 990899676335603760) (lf 43435877294091) (lf 43435877294091)) (lf 17248952553) (lf 3252619))) (node (node (node (lf 872488965) (lf 9297861653864642740240) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 7748371176069194350600) (lf 57727112241161) (lf 57727112241161)) (lf 12618104422856248573974) (lf 16980599003)) (node (node (lf 9887797112474035109892) (lf 954848888547278876) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1369155862660448272) (lf 108861046964236) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 1827031) (lf 3293449)) (node (node (lf 116558702747780) (lf 123157785346106) (lf 116558702747780) (lf 116558702747780)) (node (lf 516155) (lf 9002857874867945439268) (lf 516155) (lf 516155)) (lf 16712016103) (lf 3260743)) (node (node (lf 1319063) (lf 1004418175020449804) (lf 1319063) (lf 1319063)) (node (lf 1495245658989871116) (lf 120958225186866) (lf 1495245658989871116) (lf 1495245658989871116)) (lf 16846315699) (lf 3506559))) (node (node (node (lf 11074183301) (lf 131951059927056) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160359) (lf 1044909887320358920) (lf 128105521160359) (lf 128105521160359)) (lf 138003407855819) (lf 17249050869)) (node (node (lf 11745239183) (lf 102265856147496) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407757334) (lf 90169885884436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1990885) (lf 3375389)) (node (node (lf 10330320810210796666888) (lf 123159530176596) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1630403) (lf 828753594659766310) (lf 1630403) (lf 1630403)) (lf 1974507) (lf 3424599)) (node (node (lf 10805813393) (lf 1004423674323501094) (lf 10805813393) (lf 10805813393)) (node (lf 1843345) (lf 9003002003250161090620) (lf 1843345) (lf 1843345)) (lf 136905641205973) (lf 10469269532))) (node (node (node (lf 7305658333200028598407) (lf 92364077334552) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772115115) (lf 9003001974662858768392) (lf 15772115115) (lf 15772115115)) (lf 51133398229021) (lf 2105567)) (node (node (lf 9731956873) (lf 1134999473396219944) (lf 9731956873) (lf 9731956873)) (node (lf 66524279021593) (lf 9002893894868871446548) (lf 66524279021593) (lf 66524279021593)) (lf 7852564549) (lf 3309863)) (node (node (lf 12550627467) (lf 138555109113976) (lf 12550627467) (lf 12550627467)) (node (lf 15503843527) (lf 103365502009386) (lf 15503843527) (lf 15503843527)) (lf 16175194287) (lf 3342691)) (node (node (lf 10773348921001831055364) (lf 1004418178778546244) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8929188018558074372242) (lf 134154512400466) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16712130743) (lf 12483584058)))) (node (node (node (node (lf 1335429) (lf 123158389325900) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 8117197971152999383048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 134705007206597) (lf 1153058410315284664)) (node (node (lf 13624254603) (lf 95667980976156) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 882782497342357516) (lf 131403384971431) (lf 131403384971431)) (lf 1135030266232520916) (lf 2105593)) (node (node (lf 1220629) (lf 113261912113206) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 1044925280483147812) (lf 1548349) (lf 1548349)) (lf 16040911047) (lf 3506491)) (node (node (lf 6936696433977169445004) (lf 1826879) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 99740291233316286277107722) (lf 13556596784) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 7986913395) (lf 3187075))) (node (node (node (lf 1409392645) (lf 8264898028930557345808) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 9002749773083725561864) (lf 31338833158153) (lf 31338833158153)) (lf 999917328870719638) (lf 16846250203)) (node (node (lf 9731940485) (lf 8043735265026314502172) (lf 9731940485) (lf 9731940485)) (node (lf 11289920815357025861650) (lf 115458116829196) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1585320401457348640) (lf 3408145)) (node (node (lf 3691192343) (lf 13825065036) (lf 3691192343) (lf 3691192343)) (node (lf 17248526521) (lf 8560172045895129923620) (lf 17248526521) (lf 17248526521)) (lf 16175145129) (lf 3342667)) (node (node (lf 1269903) (lf 1004400584444756004) (lf 1269903) (lf 1269903)) (node (lf 12322920488879339913230) (lf 107764756545596) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 68727329415253) (lf 107212048007184))) (node (node (node (lf 1105927) (lf 981863889644388368) (lf 1105927) (lf 1105927)) (node (lf 828755251310133384) (lf 7231952413996934955016) (lf 828755251310133384) (lf 828755251310133384)) (lf 8191345281055680184474) (lf 16980549821)) (node (node (lf 11745222791) (lf 117659019165736) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 91269397528596) (lf 101717107859607) (lf 101717107859607)) (lf 1990887) (lf 3359007)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (node (lf 11953940565911115702338) (lf 1044926379994775590) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 2072817) (lf 3318163)) (node (node (lf 15100813457) (lf 14966669354) (lf 15100813457) (lf 15100813457)) (node (lf 102158438020455122562727954) (lf 115461874925636) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 1135043461982863572) (lf 11275624488))) (node (node (node (lf 22541129293829) (lf 622616) (lf 22541129293829) (lf 22541129293829)) (node (lf 1400997) (lf 81373255860236) (lf 1400997) (lf 1400997)) (lf 53332555767837) (lf 2023663)) (node (node (lf 720655664502898824) (lf 8855446054063609479208) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 136351858475176) (lf 120956211920916) (lf 136351858475176) (lf 136351858475176)) (lf 16443580645) (lf 3162411)) (node (node (lf 1286173) (lf 1008922871206674508) (lf 1286173) (lf 1286173)) (node (lf 8486466157489704943750) (lf 120957688315946) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040911023) (lf 3342697)) (node (node (lf 1026913085091496068) (lf 14966898758) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 51132995625029) (lf 16577781943) (lf 14228676692)))) (node (node (node (node (lf 1597575) (lf 1135023667417153620) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 6936642379230459625480) (lf 31338833174565) (lf 31338833174565)) (lf 1098999269653364932) (lf 2056315)) (node (node (lf 13624500363) (lf 113260167282716) (lf 13624500363) (lf 13624500363)) (node (lf 130853629149326) (lf 1044912086343614476) (lf 130853629149326) (lf 130853629149326)) (lf 1135030266232471708) (lf 3187075)) (node (node (lf 10182981046450943836164) (lf 131953610063926) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685107357) (lf 97867541135396) (lf 12685107357) (lf 12685107357)) (lf 15503777959) (lf 3547567)) (node (node (lf 8117414155484147122316) (lf 1004400582565707784) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1053955576127045770) (lf 14093533232) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 7718199347) (lf 3416479))) (node (node (node (lf 4630683653) (lf 100065222246416) (lf 4630683653) (lf 4630683653)) (node (lf 57728186064937) (lf 91268592222216) (lf 57728186064937) (lf 57728186064937)) (lf 1794139) (lf 2072701)) (node (node (lf 1171471) (lf 8265123215508996046876) (lf 1171471) (lf 1171471)) (node (lf 1089973376620322978) (lf 134149814779916) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 17248821469) (lf 3178773)) (node (node (lf 14429642899) (lf 15033172044) (lf 14429642899) (lf 14429642899)) (node (lf 140750106329248) (lf 8560199067492894195748) (lf 140750106329248) (lf 140750106329248)) (lf 7181262891) (lf 3457359)) (node (node (lf 999887088542466190) (lf 1004418176631062564) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 16040714439) (lf 8117459208518689669180) (lf 16040714439) (lf 16040714439)) (lf 112434676557187077582389332) (lf 1116999919636250640))) (node (node (node (lf 9597689991) (lf 9298140877041540218896) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962452104) (lf 103363220307976) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1810525) (lf 1056879)) (node (node (lf 1187857) (lf 136350717116456) (lf 1187857) (lf 1187857)) (node (lf 828762948696850582) (lf 909808493555744788) (lf 828762948696850582) (lf 828762948696850582)) (lf 1925283) (lf 3178789)) (node (node (lf 6107389979) (lf 123159932829786) (lf 6107389979) (lf 6107389979)) (node (lf 97926681115943859833552900) (lf 103365233573926) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7584211051) (lf 3473761)) (node (node (lf 352291) (lf 1004410480989077554) (lf 352291) (lf 352291)) (node (lf 133605361361107) (lf 134153572876356) (lf 133605361361107) (lf 133605361361107)) (lf 2023543) (lf 11677491246))) (node (node (node (lf 9740061028098481635332) (lf 15033171992) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12684927117) (lf 7231862344203410636812) (lf 12684927117) (lf 12684927117)) (lf 68725718556749) (lf 2105473)) (node (node (lf 3422773267) (lf 102266258800686) (lf 3422773267) (lf 3422773267)) (node (lf 94905178124558541550665754) (lf 6789149506826970382372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1876133) (lf 3178801)) (node (node (lf 51131384569877) (lf 1117012562409111628) (lf 51131384569877) (lf 51131384569877)) (node (lf 1908933) (lf 12348489776) (lf 1908933) (lf 1908933)) (lf 62129856913457) (lf 3441009)) (node (node (lf 88859811120682653817520134) (lf 1004423676739420234) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 46734814781461) (lf 70926621122665) (lf 16107462768)))) (node (node (node (node (lf 1335443) (lf 6198808649475800924176) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 6125057697579801018376) (lf 26940786663433) (lf 26940786663433)) (lf 9003002017000365523092) (lf 8389615675)) (node (node (lf 42333143965709) (lf 123155772080156) (lf 42333143965709) (lf 42333143965709)) (node (lf 62125695688745) (lf 107761535320076) (lf 62125695688745) (lf 62125695688745)) (lf 778327) (lf 3285391)) (node (node (lf 954848892909928580) (lf 113262180548666) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548445) (lf 101166076067876) (lf 1548445) (lf 1548445)) (lf 13282196226605860044900) (lf 3293509)) (node (node (lf 188431) (lf 1099000913752653832) (lf 188431) (lf 188431)) (node (lf 42336231399437) (lf 1044956066809086000) (lf 42336231399437) (lf 42336231399437)) (lf 16443662515) (lf 3359103))) (node (node (node (lf 11074084997) (lf 116557896908816) (lf 11074084997) (lf 11074084997)) (node (lf 89464347826474012186542088) (lf 828737101985349640) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 121510733439179) (lf 14020102025498824769596)) (node (node (lf 5301739535) (lf 7822203205952626606120) (lf 5301739535) (lf 5301739535)) (node (lf 31339772796967) (lf 738671705970737172) (lf 31339772796967) (lf 31339772796967)) (lf 942115) (lf 3408153)) (node (node (lf 963870385950048390) (lf 119860592590926) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 581699) (lf 127554355527716) (lf 581699) (lf 581699)) (lf 1925291) (lf 3277139)) (node (node (lf 6509830173) (lf 122606686961702) (lf 6509830173) (lf 6509830173)) (node (lf 1974479) (lf 9002956967253887303740) (lf 1974479) (lf 1974479)) (lf 136905641320661) (lf 119859854393368))) (node (node (node (lf 13355835527) (lf 85767007469592) (lf 13355835527) (lf 13355835527)) (node (lf 12550791339) (lf 9002893888271801679880) (lf 12550791339) (lf 12550791339)) (lf 53332555816989) (lf 115457138689183988937637950)) (node (node (lf 10035244966473436872716) (lf 8855274917277769089064) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1107986125593821334) (lf 103364025614356) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1876069) (lf 3309861)) (node (node (lf 12550643867) (lf 136354475212896) (lf 12550643867) (lf 12550643867)) (node (lf 47834057990151) (lf 120957419880486) (lf 47834057990151) (lf 47834057990151)) (lf 7449731119) (lf 3162467)) (node (node (lf 1400995) (lf 1004410481660166204) (lf 1400995) (lf 1400995)) (node (lf 133605092909203) (lf 120959835799626) (lf 133605092909203) (lf 133605092909203)) (lf 7986667575) (lf 954870335063883822))) (node (node (node (lf 11342520453) (lf 119852807847960) (lf 11342520453) (lf 11342520453)) (node (lf 103365502861452) (lf 8117306059743079727116) (lf 103365502861452) (lf 103365502861452)) (lf 123709890978005) (lf 8658034801)) (node (node (lf 12013707411) (lf 119858445107246) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393267) (lf 8560036937906308562980) (lf 138001394393267) (lf 138001394393267)) (lf 1892455) (lf 3227955)) (node (node (lf 85837127663781805736280076) (lf 8265123246295321624660) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127556637982856) (lf 990895278289027120) (lf 127556637982856) (lf 127556637982856)) (lf 13577380161132323209264) (lf 3539313)) (node (node (lf 100616656707719) (lf 15571083368) (lf 100616656707719) (lf 100616656707719)) (lf 64327672045589) (lf 13872528070710259515448) (lf 16643981379))))))
set_option maxRecDepth 524288 in
private def p21398 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1afc3a9814d029201cc0d08849078e12bc4af46d1853a0a7c42483c912c51b3614980cf018e020a144c6d1034507be3fe804703de13ec087887b18de0c3c17782bd062a0c7c49588a318f604840dd80f102020fb41448457082d0a260a9861f064e05f436686c70e2e1e843ce870d05ee0ab437e878f0f0216e431d8c770cfa258c1e2895e80030cd4000887b11ae259c1778b250f0a0a241648c6110920ce457a81a91975000600085cf07da1ff446b896718da31bc27d859f0b3607bc62b803f10f631844248335067201cc17781a503920af418488a312560c4450b8a551942292a000c967140e2874000833510f6235c17782bd05921bb43c28289862224ac6308849067201cc0d28a5f060a241412c832b053a02f41448cb904791bb65938ac3162603cc15686fd0f1e1e042dc81150f090cde3c586ec800321ec46b8001066e073438fcca3109201cc512400185de0b24000871f0f0b2fcc451471f90f6235c188892b18c2328c424833900e606945108a5f053a2412000c2ef05920af45938b1317e604841f685b90f021e143c7874f0dfa1c7c156800106aa03c4591804902391c1e3c58706998311d44af4a1d940e259c50e87fd008e13dc0f74a5f84be0c1250eca1d066929360af818e943b1ff417782c9057a21ec63788d718c22124509833900e606940e488a3198228745268a5f022a3282660ccc114aa285c525840119413306188892b04de0c12503cafb140e011c46b8c61109221ec03983390352072408e8cbb002a020c5184cbf8b720d5465ecc710f09281e43d8bf311461ff446b8c61109201cc5034cbb85460a744b18c111209281e27b827b03de00fc5034cb9988e1ba265bc18f02c2123a35dc6bb0f0932d627a835a9967016c032837e852319d414881b69963019428b836e995f033c065802286ab0cf41aa4cad89a2005c6214cab891612ea5bfcadb16fe05cc54a4aed95da0fe41fa8ae295db2bb42008bce87cf0d2c1f34ca98e2e1b3225ac49b0969329e5678b5702e62a1a50dc5630ac21372507c7550f131e2c3c44a0b893606fc23784b09407282c507817702f2280a507ca1b02e6283a652c50d0a65282e50b8a0b02ea2962651c05b007a020a650c33d006e04441aa82ad18b21c621f3c5a907cd327e1a583450839327625385ed06d610ca1f3c10b07cd28d61bf83b106dd284e01f805b01051bce38a86f2940f28d45098173140d326e025835a993304041f44c978022005c0414c95991a3242649c0150105324602d820e991f129425383e2991b14542888674855b07641564c8b8c520c22644c34b07cd1a9e3a786a68e570774286820a8deb1cac37a428b817a0a2a643c629061532160e4833299070a542b5c56f0ad613721a8c33d06a132060eb808704b931fe349833a8eeb258c4ac877512cd31f6271835498f7011c08e4c798cd219843094c778cf618ea63ac1d7011a0972639c5cf0b3a1062638c74f0e3d31be27e804b03dd31b627d85cc8d771d3c35d4c6b89e6193c2e646bd8e421c5435e4bf58a2e2fd2634c4ed0a1a188a633c69303a20ce23bac67b0c3a119431e857d0f2a1e5c3ba432386463196344833898c7126c34184b298c3073419c4c5f8dde1b5a62ec6230d0a19d262dc6050c1619d212dc08d04b531663c786fc98af076c02381ee98ab08ac10f8af898a72c1c10c8b4898a3042c1f542c586520b12627c6a50e3531361a3805f01a60dba625c08f07293126253813b0046056c0db4c478f421bd2622c7970d91189639587328c47189431184dc988707741064c41811e0e5a5fac1dd17e930fe34782eb0675150e2a183970726006c31584dc987b13bc30485329877067406f4c398aba07cc1454c37811e0e623acc75b0eb130d631885610ce930ce2d4810b057130c60638c2f839a03ba0ccc59909ba178c2e84197832e06940cc4c2d880203cc08b41e789ca079a615c50500aa0d8a614c219184f07943c8c0750db21a963c886a48087010c08e46158a360dfa308c6150cc61842612c23303c9308e11681e483c7074c0f14c2183a6308234fc69f0f0616ea0f4c1d303d1308601881e8983f161c2c18674983b0fe407a8116983713a40f44c198be204f42184c17837e068c25886cf0f421d4235cc1170dba1dc435c4c158d861d6c3c64c138352069c14c866f05b930462b38298824f189c2284121824e00340904c0986923022607cc05023930262a28097072d000e31883068003000c0008c08980b03f407d81b68dc730143714c0d895215c41dd4c0b80c6008a604c59305591dce37387298e9e1ca2395c7a10ee51c8e3c7872a8d2f1a5c3914c0783b607ba602c78f0ed1300e1a28c028ddf1e3c377473f8d3e1cfa3b5c50106c11a6e34d876a8e031a7c38047258d361c92372c7910dc9300e27c841506b530063c786e28dff1bfc378c7870de12ffe0e1849b00e612cc5fec0e317f71d5c358c77b0d6104ee09b813b00452fe609c813500452fde313816108a12fd6032820e97e7072419c4bc781fe0ae25dfc6650bab098414b45cf8baa131c2e74bbb835206bc0ca41e583a607925d9c66102be0c22406c34b06920d145d98bbb177e2f1c1ce843910192fc607f802309b20aea5f7c05d00c206da502c04506b5009e5028bef004e00ac5344bef940a28440188a02940b00a401780351409) (ReplayFast.packedGroup 6 0xf141bdc9431276258c2ad8774828b21ec00081f105c2259c46b8221028a297c43d81bb05de0b8446b830f062a051449581530c3e0dec42482a3053a258c4828567078a0a544af878184b219f423a871f96760be4388c7110eb90dee30f815307da0af40dd83c712be2b1c59f867d08ea0dec59d8b2b0ea2328438682f68b6b2c2c10f8a28841b042c2d482ba80030b840008279041908fe039887a841b0c7c451896710f608342e78121129616d408a8acc841b2bec46b8967114621ec177871f00d226e419682e1061e0b44167805b047e2124041800b001a00ec020878112be19f423a820d160e08f427386eb0ee218fa106c8a312ce11d433e81bb11ae0c3c3fe82a3053a258c4828567062a19d4106861712a618f409887990d7e052a11fc069114606ec4b388d7061e0f1c4af867d08ea2cec3aa8753066e1dc411f84e10c7d1c7e0dd830f062a24ac38f861f078e257c33e84750f4b18f43cd87a38eb22cea3d0c34914691e7e0ee8a1c8f2f077464a4795805630a23c7cc5518a512c634084b08f170a7c61c478783c22fc23c1c4a319551dee0168c7c85170cac145476b83ba31a212dc53704b51d6e19f876a8e9f00d460d41e783a6079a2a1c3490a851d3601b8c2c8e2f1394611425d83ae09721b1c33f06c50b1e19482c683ef07540fb41f583aa07d2161c32905850b0619482c0851b0cac14642af83b20aba1a9c33d06a50d3e19e834e86af0cf41ab4361867e0d8221ec49d08790eb625083ac8e231c5c388470b8e2e1c2a35ac7170d69068e3ad81a28d971d6c36547398eb61ce238ac75b0e991ace3ad86b28d871d6c36141598e2a0562370c7150dc11aae38a86aa8d531c5435440078e9e001a3a0c74f0e811de63bd87788e6f1dec39b47478f161d1a3b8c7970f291d2e3cb874a8e631e5c39847618f421d82350c7a10d411d263d087488e8b1e843a247338f421cca386c7a10e191c163d087048ecf1dc43c147138ee21c4a37cc7870df11b563c786d48d2b1e3c34a473b8f1e1cea32fc7a30cbd1d963d3865e8ec71e9432f47618f3e197a260c76309811d7e3b084c08dab1d7c26046d38ece1302367c7650981068e36a81a28d8b1b4c0d146a18d9e068a0acc6c502b1001e35080068d3b1a7400346998d32001a34ac695000d2d0e024841106b50bee19382fa85ef0c9c17b42f9864e0be2212c49f0849109e24f8426875f12841d7438f86820e3a1e7c343079d2cee24d84b0895b126c25644af893612ba593c3451969049e25281269427090c5094b2383a231fa58dc1dd192128161a28a0496330d1464d4b1786963262589c1c518c52bf629b8c7495970d246254ac98b523142562c349186d2b0e1a48c4095830cfc6154abf89122fda1ddc4a907751136252844c86b70d141ad439b86920e6a1cac34907290e4e1a48392957b07845e343e386960f8a107c1dd041d082e0ee820a8423077410842b583c20ad215cc1e105710fae1a583ea87cb0d2c1f2420983ba082221ac4a7086910ce25384328863129c2184a2f81962efa15bc1e1056d0aee0f082ba84d7077c135436f868e0dba1cbc349072d0e661a4839887d30d2c1f4442d894e10b2217c4a7085d12ee25184ba88ab129422a4451894a1142227c4a5089d114e2528452944f0d1c6584a238696323a508c1db18dd0c8e0e483228dfb129c60c46c983c230ca259c049180501c618f807110f510ee2c9863a80e301c445189670b9e252c09081150b5e2b32038c2ef11460cb446b86c900e22bec03489b905de228c0dd89670c32235c164805b0dfa2124041803b0f02257c24d867d08ea10ec4a9813102961b04258443b893630641e883cd12b2055421d87490f4212ca37ec8a303760c3c4b38619078e257c24d867d08ea12c458b87530b261e5c3ca863a80e30cb4187858d12ce2bec1648315125601c442480731446164c6358a2e80e306ec1e3895f0cfa11d4514814100e11b264dc82ef1146235c4b386fd0d922af41648ac10b26165c5668ac5080a12ec6608ac88d930bbc45186c9007a324c08e46fd8b1a259c37e8abd157e2844164823915822b2c2c98acd140f13bc2e646fd8d9221240398a1f0592288c2c98597145e103451346c9878e257c23a86c916762bec59e85970b220b242098b1a8d9310342038afd16860b242c98b188003281c0008b1e80e3126c25887530f2e1b241938153182e05fc05b809b01dd00060008967140e01c418f887b11461bf452fc94b022a2b1a37ec96710f60bbc19686fd114512ce3a884b2841b306464e83d107a608340b682910a7618d23c0c3c51276258c04f82a314e51bf657d82c90df91c7e424807314511bf64dc8a5f07da0af45638b17022232841568b2b0dfa103c3c78b410f0216e2038c07115ee1c7c52ac1cd06751c7e43d871f11ad292e0a486c18eaa1afe3c586c080e30cb417788d700e2051643d89b900d20cb4177830f062a0c7c49588a30242054c0a28a5e80e321ec1878315063e24ac451812102a601c44c88145149628aa0a2c1bb021e115c203817d18321b244a9879702621afc0a2407180e226e452a8a5f94962cf252ac3ed0822104c5958cbf1681292e25d8cc0943b08241078511052d285e61883c9120a0a7c4b14a0784f200023c2c29d054624144b186ed8ace0a5a0d0c1bb022a11ec0be86c90f2e)) (q (ReplayFast.packedGroup 6 0x1ac43ab84ae8eeb152c46b893b1146257c2398849013e258c151868317fe21ea2a5c95f0a961dd2634c6eb1255152e49d88a308e621240de800110021ff43488339066a21ec0d481ab05c20ba448c812f18d224142b38c1103e207f463e89670a96188c33a85d7058e1c243ac84ae98fb04bc239809f037a19f43d187550ea61c1c3988771077e0b1c1d389430bae19641c186750c7a25643198311125531a6348887b00020cd41748339034a31a463bc54f12cd31a605e8919025e0ca424d81bd00021e8c3a887330d420efc0aa815312862564495855f075a18cc1c08c628eeb24ec451895f1092258c1e5877512ce11cc58987550e0e12a400088010ffa1a2419c833510f606a417082e9123204bc63482a1120a15c414c81f103fa0b1c2eb86750aa2188a634c12f08e62c4c3ab87790d621d543838683013e06f406f80bd120a15c414c81f1058e19742be477588e62c4c3ab87790d621d4c6228683013e1dd4150890501a615c4375892b062231a23bac1bd0eea037c2be8311016e02f42aa892b0dd6241263ac25f0cc2199418581af0dd5049e09386c9191531be12f8c6d8dd619ac1854c6988ea187c0d042f98c3e0be2631c4550d920c2262ac0a70d561b4a000c31f00011ba6374857c98a712d4360814a83431a0c0d08b1298a301a40f882529897054c620c17f188a1d4c2574c3b8dc21c82356cc470d5930e624084ba986f18841c1843c986703041d7400186420002616c63308a930ae2a684dc985302bc05580229847115422983d1092d306e2ef8133084d15ee30f84750cfa0682000c8a312ce00042bd895e80030f1434980008f37031c375c25f052d00064b1893b12ce000445143c38cf611f40aa861d070618f4375843c800319ec23e8001061e074419d831505d224ac43d8919064e054c30f81bb025e18f43cd87930d961c340bf82f90136027c12c88490786250c25081a3016e03040778905048a0a4a601c63d0f3b32a43ce400186420c7c000895f12ce228c2bdc1bf0af5297e02d8c429297310c16f457b8cfa15ea3bacc3b02fd15ee23a857a80030f14000458f82c2114a000c00112761dd4344895f0cee259c238858f167606fc18f88a28eeb1a4c00046eb8e2a1e6a359c16b0c66114a32bc11502f9160633784328af7163c59d437b85f2096414b423f8b02195c2bd40019276258c00088d7047e257c1bd832112cd0dee341830f08e20dec59d86af838621ea1bdc7530eae1dc43bc863d0cb615f41168578847f24ec4b188d714be0dec11f894b114508fe18783c7109206f404f823f0d5e311418c81d112561bac3ba423f847e038a1bdc96314be0c3c35981cb06f51ace4b1893b12ce19ec52f88d7061e228c23e887b03760f1c424809f00e6038c35786b30ee21df431e865b0af9297e46b82a3078e212250ec0c7052d252e24686d08f0700fc603477582a605fa375c783129611e449d400186420002374c6b509691b460e584ba8d6b1d643be45af8ae20a5a2c7c7530ee20c3c18a892b0877187c31e428781c21ad42bf42778e7e1c72000c31f0002228c2d7895f12ce09dc46b86d108ea19f40df833b034e06a40e68c0284ef235c4b3800114bd068631e87710ea50006000887a80e3089c587400185c201c40d08001114616bc4af81bf12ce11d433e88d7061e0c5413b826d12560c9c0a9843b143a163463681bf12ce11d433e849b0c32235c034803f047a07c43668b3b173a2d9448287590b1e0a1c3b2443b8c321ba4375870d0ee210ec17b41a1961601c613c82e1114616bc4af8967000201c446b83151256054c11081bf08ea19f430c830f03422cec59f875109de1c345a0859305ed16be43d8b23114600044b388d7061e0cb43ba85cf0242252c2d7811518362b723bac77518370f141e389630546212260bc6f30da52fde2788c06959b04c40a440018002259c5668bf7182d30660b08958982f235c45186d1067606e40d381a903a207344af867d08ea300e46b887b109201cc24d8a43007e284c6038083098e0c541368015057624ac14982d7064e054c4828919017a2cec0978bfd8d421d42566c001159a2fde0e4833a97e3015c02c81b6890713b4299437b89760ef41e2848306f52f1e5fe8b12977f068c3b2477f81be15f435ac6b50efd2b3646b89670002297e45186d116151e1600980828e3f139c65f46d1861e0cec59181b9035207344af88490cfa11d43c28259062a24ac0a9861f0e3d05161b2843280030c7c000814504f21b4445147a7960e139c58846d1961621ec26f89670343235c0f883151256187c0a9822103760c3c0d08905053a0a0c42482f9078e1b423d1c67d0f0311d459d41a191ae068442480c7167e0a64608856f0a651b464af870f0cfa11d43d141ef81960a4a0d0c1bd061e0a8c4b183150ace0f14495829512be054c30f8780828b228c00081f105c2259c46b830f10f6051450881ef0f4e00fc60384fb062a09b449586cd02a624143688a5f0342252a52fc3ed170a2e7456c8037197d1e9e46b87a714be252c08a8ad894bf0cb44b388d7061e1dd44af8475037609dc50eca1d109228d60398a42943b19f461883c90782241459d89631286157c50bc7570ef215f23d3c27704da285c42482a3053a258c48285b58ace0a520a2c8a30002235c2da814516151dd625d847f077a) (q (ReplayFast.packedGroup 6 0x30540a445cb89e619342e54cd78e3a164c3b385b880ef014c03b4cd58aa6334e26985cc99a30ac40f2414380a6050c03b4ccf856e0ad426780150421333604380a49997151404b826a999300ac0f34cc78482315a662c00d06b5330e25080c10345330628b8065042132fe296860c958b14f45624cbd802602d265dc4f919751b0e38486c3029132ee2078a04997314f42a94cb589ea0102658c101024532ae0f485b919531d9c36e404180820d6a58bc59d162d328601f84fb89f6301a64dc05b041115f62ae857c99330c9c30f8760992b077c0ee82948b4f0f7c21a45578b4e155a2eac023195e1752648c09f037a05fa647c5c10b9215aa63fc2970532098c0fe84dc98ef176409884268ffb071405f87fd0969302e0db8105181531d6098868118db070c634c1490d7e1d5425a4c6582d618cc2284c53818603140114c4982a6187c17b4c19863e0ce2601c1c509692ff60e68bc785da282a5c8c1310bb2109254ac47d0de92a4637086d2945f08bc5874a0b8d1e0cea3aec75d14162c841158b78941708e41198b048ebb28fc529822d14491bd618886f48cbb1d543ab87890ef2180432e85788e1712d4163870b0eb9259e09d843282130b9408442c785ca04bc2ed82c692c704f421a495f8c3a1e924acc5d90bfd04260978952820b042408281b691730f64249488188e211cc22d88b890c70f44216485f90c611c423a885e90c722042398862916b11c4239846b116902e634180b892a71a044a1c1c318a5057e0af81b69277057c185492b997a16da3a2c1330e8924662cf85d0920b06f433d809f0ee9037e5fd80de8407033c101829891af0f4421848a3893604c45fe84b490f709d4185484989e617323a4c5710e91200634984ba8f4706fc3d147ff8c3a18f22bec2a10af91ff61d687378e6e1d5a3fdc13d08651e9633e87a48f370a640fd820305dd1e2e1a58349089d1d2606982988e8b177c1624735802a0472362c6c502951abe174833b0cc6199435747018f3a05fa365c6cb0e1d1bd60a9861f180605fa362c6bf0d8918ee3ce863a82530c9c38686a105ee04a415482da8d5f07e414c81b305b91a761e886fc85570c5415545af81a616ba32dc0a50cb31aac390454b808a2c9a1c5c03d17e2008a17dc03d05832fc404140b9837e045405c8a0a82e309940b842b198760d52155cc7504be0ce40d281a918d904ae0d48338813b1d143a884b4800302740958001025905c61588022825b1a44630412b8a96257c357896312be1a0c49d8001013a0aac0a6896708e22cec3a987710ea21d2438687550d7e073419c86670cca0ccc17088010ffa1ffc3fd8171114602c41608905018e1e6c14b8299186224ac12c826100d2091402d861f0c7221ec17782bd059e06dc0a7816102b60bec4ac80230b2610f4012838b029604b409582ad0bbb1c0434e42c18d0600040a6896708e22cec3aa86bf039a0ccc170829f11ae0ba443d8919025e177407781af031e043c0a441718d06000404e814d12ce11c459d87510e1a073419c866502e22414063879b052e24ac12c81a182a606820b8c683000202740a6896708e22cec3a881cd0672198419982e109360cac14f88d705d221ec48c812f02e21a8406082c08bbb01a40a5417192321d4c3b887310eaa1c1c000814f02aa054c4ac892b06120aa436482c508aa19641c0863d02e20e9a155c95f0d5e0aaa17cc55d0f161bd42be42ab92c6257c155893a85eb056c0ae80228557027415588a30d060c8c4b3847116761d5c3bc857d0ab60b061e0894285571a0c2398b3b0ea61d5c3b88779039a00040a6833912ce19942be865b0ab6157431e8943120a0c440648c6883430c4417c414d839a3192071c161032902ee3a5873481731b040a6409d8002319c0718001066e257c24d809d10922e44071800110021ff43ff87fb12c61a0c15182a111ae24140e48c8506460ce417082e912ce199463a8a2f123221ec4958329025e187c49d83cb08e2034c58981a105321d543a887530eae07c40fd87070ee21de416382c10c7219742ef85dd05ea0aac2bc89530d4213842918c49017602e43b480250d29285e54a8a8f073a2a4204ec54b01c6000419b809c8dd717a433a45a38706157c1d645598c5a0c242abc5a30ce90cde0e4823d8d220ce204ec0e3066e02744af896310922e4450b80e3000224ec1e5847101a62c4c5e38c190ea624ac398823d005a0ea204ec8491722285c4b1895f01c624ec04e83cb0ae2034c375892b047a0cde1918966847f1a6c36c423d81a615c414c81f1052e09643418b9100021ffc3fd84710c3e2c4c3aa87510ea61d5c19b87070e1a1dc435887790c7215f411f8c850cba155c2ac84e105c231dc46b887b00e6038411e819d03d20bec36b85930da931de17081f103f2246443d812f058d31be33282989833057c6374b9180020714633895e942f24140008c67142d2e065c883a307422e025c8cb87073e2e42318c6310615285e4b1884901c6257c3418a1701361dd250bc32312ce07243418c19142e2c4a60cc00108ae117460c8194942f157450b477f8d2a1b5c0f44775817a15743bf40e381c6152e0008c6681c71dd42a588d71276228c4af84731092027c0de80010d220ce40d4887b01c624142b386eb125631dc63ec1bd0f4615ee188857a81c701cc14e80e317ff) (ReplayFast.packedGroup 6 0x340218ec03909ca079436f86d918e21a6c1a98523063a34941ce8722870b1bc44ff84e513561e1c27980a5094a1c5c4d48ac513d20cf401c81e50dae1b7c638835306aa0fb469285d10b1a0e141ce83ef13e50e1627281d30e4627dc1c286d48f0f10346874717896626aa378c9ab014a27fc116821b046626a44df82130cb726540748ca287130b2415b4385894a12a41c48385127d17de13d80a5135116e633381ab0671029668580a4880b101451145018a06140438e44fd80320472053c0510f29029605289ab014e00c44ff84e509fa1c8437086f289fb2d0c2fb8d250b71130607f811c83ff00c438b40a7814a26ac053803310fd02a627e8b18814f02944d58b4313fe196c27085f7013619b40da81b1014e02a44f289e7136627440f383410b22011c13c84f713be09bc04c830b1392075c29b8c1709820bcc37889d704b603fc3c382b50506301c0ff89c08153026c0da84a3035612a4054839f136a0f2c02384f701de020460340a9916616b405489b49167199c0d582790671029e05289ab014e21fc1cf89f490ff2d0c4f440a7814a26ac5a189ff0cb613842fb80a713ca279c4d981e70b2202241a084a3094a09bc2a789c90926075c29b816f18a9029e05289ff0cb6138443f89b504de153c4e58087014d21fe05289ff0cb61384044887e8cb726ac05289ff0cb62d0c69289f913d60224271839f10ff153c053c4a3094a123c24983ed02de0d5c32c80a68cb702944d5865b1a4a27e232dc87f073e196a43fcb431a4a27aa32dcd25015327fc27180891686128c25480a907960fb406b865b06ad02a64ff84e30bee16e439086ab01510e3e1c7871a8e5f00f464981228d77140c028822703e902a625184a5095212441e5816f01ae02a22fbc4071a1d16e64f489f5140227ec1fa8d2285fb128c252840f1a5e3442052c9ab05fa27f405289f50b72348433386710c1a0e8425289fb087225da2dcc9fd05fa02944fa83a11a4227fc25384a50b7228042fb89fb08721aec3978973096a129439782e10eaa1afc566887e8e5f070c43f46bb894612944ba45b9940217e44ee431d894e12a428185011386289c4f641e7894e12a428185011382289c4f140a593d219c417e86670c1a27f44ff84e300660e8c2dc86bb0e421c6c35586e10d36280418e85f913ba029428181e7133a089c028899d13fe138c39741e78ece26e410d81e68ecf092468640a593ea022401984a709522714513837f048a328c06b80a48e3b129c25489c5144e27ba2dcc3fb14010c7618e8a008b6f129c2528d14863b00cc271866d0cce128c25283fb0d761c743b385b9082e26044c1845d08be16dc4c388b30b1a164c2c88655063a32044ec45b987f6138c25384a502020fac2c685b88e5f128c2548c4f0a42035c2ba83ca8e5b01245934723894e12a42818501138e289c4f842fd85fa26ac25989fd0e4619b4396872f0e7f288c4fd472f87de340a396c3a11446026c33684a3035606c425289e70872340c4ba846d08de25e4454832503291c8e511809b13e627dc4f283a307de128c0d581b1094a25b44b7845d08be25c4453864f03291bce2728c2085fb0bf44d5451f8872330a1c7c69b0a3d0bf64fe89ff07da105420682fd139e27d429b872313ce10e41c7872f0e5a1bcc39f8cc313ae26c468e47238a6e0e84271803306ae1c6439086ef0e461b841c789b11a3a27644f089b70e2e274a4f0c27913c20bcc57e4d1d8b3e320607f82ba93630bc464042fd881a10541f6809b13fe06ac0d884a51a3a09bc4d989bb136e26d427180330d7610e438c873b198626bc2cf80ff05760bf40ca89b102f2227268ec9ff07da10544f4803109ca347435d89fc9a3b139468e427784ee330a698c2490f0533be2758cee959712942548aca8ec71e243b14d119976128c0d581b1094a12cc6884d2f8ca2123a60ec5910d6a3072696ca0f0c0134ae09881c30cfa292c59d4d298812288a34fc69f0e39349e49b889508be24d2692c64d09461294209848e968713d45a14d23873e0d5a690c40b1a1d347e1ab8d1d987633ba2a2c4d307d50e6e25284a9012e15141cd4d1b8b3e0aea68cc4a509520e541c9800b098a0d6a68bc7890c012b2625384a515911aee1d183568d6b1aec2dd457f8d062c4c35a857e9a2b04041f549a789ee315a4d1c4a7094a03c407a80f3134e268c2d483ea9a1f129c2528d0e9a2703fc63d4a238b3a288a688c18f0921343e08083e495930d2c5644d0d89ee1e0a674c52119d201d2685c4a50952342629e8392970318cc0b5830a942f2e0450b4ad794d62b5c1cf8ad48963126c23685b30962283c2ff4d078d16184a35bc05503e90e3e04483a1071d045e08b83cf0e761ada681c3cd08ae340a682c6270899340e2268439074225b2680c43912d91ae60b986b903d133fe29e839699fb074c3a74cfb8a8a0e6267cc48f02c2125a664c233199133de280805306c133d6164820e99e708e41198a7299e3140429146e58dca1a624b1c5f112c533be01c81e899db13a42c981e5055a316436b4cc381f2165c1e7476599861d92675c64d09e6174a674c2a103e9339e21c83ce99cb003400c80b4871f10e41c74ce38a021482670c1e518760d4a627c02d06aa313c03a4cdf84fe14fc1354cdd8e521b3a393c69f0e4d305e29b8c1715f9336e266855299b3)))) (q (q (ReplayFast.packedGroup 6 0xb6409c8c4289630f4c21842c5834a0ce20a4c1c3096104460e1849b0bb604bc194867f08ea2cec3aa87510d7e1c1c64c876102920b141638619022200a4157805100ea1a9c381465f8e96197a5fdc5070a650dee2b6837a8d8319e42d985fe828f11bc08a84af0d82051a5dfc1d1178d2eb61a58347085904f609e82df0dfa16a60f0834b0b521372357c2e90d5e07e46094b91975a08b458f48b391661c625b0c36f06fd266e0ef81dd0ee9109e5b0899a86bf070c51187550e8e1afc2ec8131084e254c0a4835f005201d25b0c22d042a2d82593c3d3085915de26e83d30df908d62bb82350eb92c6600482108b4719f423884ac8177055c05d85a2962f0454447479d838604bc4fd417d8f3a05f2566c5b311992b2e2d988fa957f08b410a8a38928719f44a1463f84562cfa10fc239043e08ac57f458f8cf216cc31f44898912163a525ccd90bfd04a60a9861f025128be2ed8c9894471a0425a4a0f8032005406a4a0585c20cd206ecbff01b927ee52584ae884b04f416f4133826610924fcc8a1022a25224fbcc5102111ca60e181c1105d1ade39486b68d631ac406e49f3825e0b1234cc0750d4a1a624f8c2a9058927b634089e583861c2a4f1c6830969278634184ac8eef19fc3bb49df980a04fa4eec6830ec612d231fc4770c7d27661b28572829730540a549d7825e1a0c4a149cb8cca29523c8c6b716b51be60158cc900a61e4236dc1e5054b1b6c37c82a4938f00e467047ff97f6037235bc5050d6d1c060aa87010ffd271622b82fc9343187c4d0400782a2001a4e1ca27189a0a4a10ec237043a2bfa4e0c001103a0b9441b49bf8002245c17288789377018410749b7936e294c1108a32936f08e410f8b54936b11fc17e406580ca310a4d8ca1f044228b24b9c06112e526064c08a288dc7140c35d86e30a410f0e1e18842935f199433786129343176c0978bbe93372cfc1108afa931f016c02c82de930f1a040e184b4930704d415d4981843e2bea4bbc12f12851ca63738729158125ce167820e92bf0634090493f879a02723a1c3b318121d0a459c6ef04b5228e0d980ee90ff15c41e5487b820a0faa400c6650cde18323fdc3b318111e563ca84b48f37176c30047958eaa176c68b4787941e12d23bdc67f0bb61dde2bc86010f121dda3bac0c705251d8e3ab87790af11d3e0d281af01dd1d0e2b981ef072d1c6e0e3818e8d53071c077469b80a21c64390871b18021aa434d8ce88e830fe460e45d5992a175239fc56b18fd1cf60e188a28e6f033c3cd472585421dd226dc5e909b51ae601886b8896319e4258472388ba257a21cc5070871037e0e280de836313ac0d845a38182168a0abc157186d0d4e27583528dbf1a4419d45a78bd2169a367c31118910cf619e877a84b7075c12d4615881a2c5a2cac4a5157d0d4e01c83528aef1d741148237145915a621f839889b7136c26c813b00460db421945358be21fea27cc5070a1219d225fc1c918310b162ed82c489332cec39b83ae887314e427684dc80bf017c0db4415846a08ec51744058a0607d21f9c55705750f3e0ee83470a2e188a1cdc32102990dee2b484dc81bf0a8405e80df16250bf60e88800836300e468f41918d0a18320a1c14f035e0dea052c68112b1027634081c3013a2e42020c1ab0362129428d80411a52050c4d489fb014a043c17e819113fa05d436c836388720e8445441438082011427c835b028613941f9414380821c7456589f51a5227ec1cd833f0a02050c2ca85350d9e074c1f94143808210544d5871d197627f456589f51a5227ec21c8379133a00a4029839b0eda1b7c07a83ed131e16b42808499080a0f3c4ea87430e7a08e435487250a4614840a183630bb219fc2ff85770ec5101625e841513560de44ce89d5005208e40f283f384f626e21cdc0411a5227ec20a89ab01ea0fb465d89fd159627d438e8741073612fc56589f5067e0de44ce80530052001c0468275139d0e6e07a8ce68083146c02081e6836b16741f54041938a0fcc4f48041036a1014271803706aa1c6c34d87210d5627f439185750e7e185407489a9010e02244e7839b13e91cfe2ba80370c2a035c07489a902ea0e8c05141b587e627a402084e3006e0d5438d869b138a06d4391c5010a421c8c4dc822d13a906d64fd89e9021e06d420c89fd094a1bc436ccd0b13e906d61f989c50aea016c33981b5094612a4279864d0aa60f2c266853f01020a5c6214615894612a41e543f38e3a0d7430a41138b3e173203bc1d30e9e317c12d4041808201dc4f48401140101de03b83ed0e7d01de02083f713d1010627a83ed00820fb438e84a7094a1e1c1f98a0500ee33141f2407780ee266c1fc82fd133d01de087802707da34644dc8053067e1394119811300ee1a9436c8c24822708cc27281d30226079436b869513ea02244d443f387da0fcc51189fd07fe28021f9c9fd07e627ea3c3c3ed16311c8e1218ca08e2f0904508451f995207921c2c03919a1079e4d585f7014a27fc33681b1094a1e1c0f389b713422b142598d25136a26cc4dd84e3073a0fbc1a787190e76147c4d78d1d04fa21ea18ec22d046626520f3c9ab13fe0e1418e85f509ca12cc0f389d1045a148c32dc76f0dc2078a18ec3850bea26ac05289ff094a26a4562831d042608b410d82330cb626fa378c3ef073a) (ReplayFast.packedGroup 6 0x1c1e2806a80db077c0ed827e80d701ac43b806b113e001c035806d0aca24244b08001038219942aa866f01160b841728335067625044808915061e0c540d384a106560362045c00700d601b44b08565121200040e08941094219e433285550cde2404195808b05d20cd419d830f062a069c06cc92705b6054c30f82a9041a0bdc387873903460ebc098835d12c6253a045c9010656128433586650aaa24540978765062a0ce40d2830905521b244f987090e72068c1d68155070211544ab406d80d6141c422406b800e01ac036887d0aca21743d187550e0e11d433e81c50cca19ac2aa866f10e215ec05f849910da0d7418a833506720b8417481a5034e21ac18482a90d921d1421a887480db141c40e406b8252000406c80070aca01ac0e18a230ea21ccc340849b0aaa223c44b832b017a1ff41d7835d01162244172806c811719942aa866f05d20cd419d8315034e224c16d8c99041a17644b1889a80db1f2c3e381c314461d543c487070ea21a0424d88910fa6176c09789e513e61e6c17887610bfe1a84281859301ee187430d85b101160564369406b8386288c3a887330e1a1a0433280070aca19ac2aa866f00d60b84172833506760c540d281a7033e0cac05e87d70ffa0ebc1c0835d00da054416d406d8af6242a035c1c314461d44399870d0d021994003866b0aaa19bc0a080bf0ffa0ebc1c0834106ba01ac03682e9066a0cec18a81a5034e067c16d832b02a30aa410686cf12c6115449189250e7901b62aa86810ffa0e04335890d0af60e0c4858913062a05ac631406b8386288c3aa87890e0e1d44340849b0652176c097810913ca27cc64c85ff0d4201ac03681d50b2603dc15781510bb905063aa87070cca1594335857b123e0c5419a833905d2069448789f10611036645280010252001c0e18a230ea21ccc34086650aca15543378c15128a241c1ae80bf0656036417082e5066a0cec48d8315034e24b416d8153041a1cf44b1895481b315543408565128a1ff41c080bf0386288c3a8849b0cd624f404f8473070603640bd895b02821a840a78c2308aa24fc4aa41298a0e00044258821000e15d410982a70df61a9c37b86970dde070c24d86650aca141c33781110ea20a3417089c1066a20d441e830f062a03040948838851b159441a883d0182070c34081110ea21ccc62384750936084c2aa866f19d20eb41af8ac10e160a3441b8afd05d20c4409440078cca12fc003414b8262052c4ac40078a0e1994337800705d20cd419d8b23062a0c840dc81a705b60aa430c843b111e0a84450443b800210ec4b2895d125215ec088443b8542241c668843b11ed186641080011072212c422843b8d9e1c44088428588f6195a088c6790f01001e2838213050a0c3c18a8321022200046738007122e0a8447a4007800e2284481892912ca054c30c86c71a0624e2003c2a1111e0b94150867f0382001c66882fd08ae23e404f8cd88223207441b88470aaa00044e08111108a208433f884b106a20e430c87930875044608488210222212a30cc7050e1a0b1c14181a0850b319c3328a05050a33441428ce7050a0004373866506720694335826f0616001e0e28a230ea2126c00389171142240c4948329025e02f430c42858a0e211428386e7000220743328339034a06e4335883504de0c2c511875106561a0424d8837104220e409782850e151b9e3738cd10dce1dec0008ce70ee20b844fb8007122d1b9e28388450ef61b9c000477b8a0e199428d833506720b840dc80010ef633443408ce7000e1e5448b477b8aaa277442c877b109927764ee8846921302fc05e890898d319e437a4a2f8a72154a3ebc57b123d1f4e4488a2f11251b9e283881d13ee20da358c1c51445067e4478c7d11ed036634084b512a61d5c0cf86b0800f071451187550f121c1c3a8868109360a843eb87d3111e23d4194812f021227944f9879b18d20364035806d0d7603cc35080070dcd27ee2a884dc8ee3095c128805b17fd18e63b8863893ef1a044fb89e482f7070c257817b13f51ffe3ff8b3a8e971a043a54d1199ca010a687c3650a69340e23e8c909a030a0c35b4ce98cfa1262673c87919c30a844344cd9911e23dc37a890699a32404150895c8037040420b400f801e006c05a4cc586d2019a51dca8b01b628ec1418a3695172a1c1418a8a997b002465e4cbb8736154a654c27d18cd31fe27985528a0f02042834765913e24044b08941122a1d944934c5584ca02623b2c1bb0656054c30f85db09421d92628c039006a2b8a283c6650a72318413c83c10a0e0f242b94bb995362ee41cf8bae984f309c22a4c4d8b3e0ae2613c45307b2125a015c02b184d25ae2ec85db12d531265b7828316bd24960aa8153124930de2398c40984b006415d48a3834e228a60cc4c3183130865ff825292cf2eb44b34c1d861209aa283c5070a22094a60cc4c50ae5305e23e846912e930564838c3312892ffe33586730cca2ffa609c541072d2ffe646821094970aec16f4935883210842ce85cc8d7f0b9435f419b88e2117449a417b8ea6066c622817a8d7f19e40dd81150b661afa4e2c115119910ee4e2843a93e304bc4f8474b9446176469647038cca19bc65f43dd87ba16aa32fc22b146d055e25081570c42197a35fc12f0bb6292a142c2850c33054c350413985b6)) (q (ReplayFast.packedGroup 6 0xd2406983ba95630d141a58aad97ca2f4c1fa8bea90230d1c1a485550ab60eec4084aa5825a2a5e1cd8522951b034c6064a8997662fca542c2eb0bce0b6c0d38c3e94e316941f14a538c92190c33a41418282125a528c4f3144529360e68c3e948f0ec467f497d863629320b3c16718a922be22d847308d622ba3d2cc2309251c5623a81bf0f49087638a821d12f928fe2208634936328fc10a89b0947f2a241168a7094732ccc1cf8a7c8173234c46a886501722212519cc7f0c19262629c853b0ce917c64c483388987130c66d413d86d617c409e4a3189e616742e94a2d92922334151883e944715ac26e853f052d28860bb8ab293f327e443c46ad8d5a2b1a50fc5390a7e2872502cbc3045a2c924fbc749182627da4fdc4c519a5196e32d852093ef302414a45c38b7a170c26e49f3863e32124a2c68f128927c63a48c088a27144c2f2836e93cb092465049df96b608845ea49dd8cc60b7a4ecc497092610fc20e48b99172125a094c1290925271e4e38af904422cba4e3c22d042a2d723b9c4d30ee526c61108a808aef0d1c1b58576931306a414c40c38192030c1cb497f9a1202621efc34706d604dc21883df09b925f638a8af704422c8238ac22d0e2925c62758384846f193463f4229846e08a459f40058b260012212c5f108491dce1318c82857f0afc51346bb99ee1dcc35d496d8f4616bc1ca4969837a027c392470182a60c440bf446988d21c02449c4c511251be611986f892b731cc2e6495989da16242a948d786420ce2375c0410b35129e25386ea8d73131c2a945698392235a25ec4210ad210721ecc16507b2113a08bc0f50d7212f408b47d3807a1f4a356cb3d07fe2d02145c691066907ce19087ca80a301442718c4e81c30a8c0f980bd0aba0a2c35680e0928b0bac2f38612927f133426982bb027124b649885b31279249629e8398923f277c0db40a38cb2028a489c4eb09ca2eaa399cb2b0c33138c30c453389da14cc2a946e589c6139c5f64533899a1314299456589a2132429944cb89ae132c2a9452389aa13242a9429b83be0a6a15fc6fd17e90ab617a818e83eb1b940fa42258e6629ac0bb8a8c83ef229c4b8847512dd001628182bf044a148c3b48c0118b207dc00282ac8a3f13a428f8564889713d465c423f89ca08cc664823f19e1111622584450831243e0d3833a920b179421645bf8b8e16fc26e456f8ade19d227ec1c7016206520b4c16909f91f5e01d87d691af0c7c11e489389a6174a3ccc1cd06651b063cc87890d8118ee0b5863306110a1623d863b050921d6024835a89fb05940114391801613f209dc3d10e0a218c21786690bda06b409d84dd07221152438c62708a921660b58c2c8c5f18ac31784dc909b02541cc45e98a1217a426e449d8942127424f849b13120d944be47fd8dc233223ebc08f00451f4e08080228f971a2419a47c78f06130c52f47a78a8e30aa3d1c09719f51e565f782108d4f109c35344338bda10ca3c9c557056d1e1e10782d10ce91b2e0a981a10d9632423c0c4e919551df640285b30fdd033e067820e8b6716cc000477b8b4a168433a44358bd219d42d284348de333fc60480cb81960a5a152caad15762a943788ab083ff07fc11682a48b37166c2cc86748ee3178c2f084dc8ecb15244fd47638bca183237bc68f14a91ba63418c02832316f40c843e187c2115235ac4e70e9a164c35a42318dd21bdc118822515e91d1628986748e7b1a4c25f4739992a008c657805b05311c5610a822916a90a6e0ee829a836b10840da84188b6316c45c240ef81de2e1c5d0840115b51ba65bc86e91609187618f8c60887b1984334860c808301044ff43ad89da133429d8c5b0a6506761c1855b0cf6119430e85790efa1c5439c843d033a0eb2399c17502f22b4a388c4f50aa51c3e20082b08e172e2454b839f17251c261508904896317a425847058bd22c9a2afc55f18651226313848880cb145c03245a7826e169a37dc34718150be619582f88def2d3c10b8b0e8dd3086c5a346e797a62acc1cf8bde8da7110c0b645418a820e4a353cb0b1736086c5a6461b80b6186a233c46708e625fa1feca9704362a12077c0ef15ba0fec56a40ef87fe0ff45c540c7818e03ba10fc12f026225a2038c21f00e1195e3418763167518f651f8b79044e2d1a2b9c50f076e15ca10fc21f157e26c2158ccef09d600e4158461989ce2d121a9ccef18760d4a11dc23b0c3228b450f82251449186630c8231042e28e230cc61914a508ee31e823b044608bc57f463d8c7a2bdc1138b208c7b08cc10c8b548c3714446214619843628ca2ffc02d0e3d17763d384e909d62e2a2d8cb9d08022b62038c071148e16c451040718bba01c457a45dd846608645a745bb948e08c451045b18466086c51845658b2216ea283ca43169a0864585449994862e6c1138b4c887706fc62043d794862c2c1198b9a875f294458f821916a50d7e0df8c4a85ef117c4b642c395262e145c78b0b073e0aa627589c6854f176c161428d81e633b20d1cb77173617e45ce419f8d061ba2085c10b083905f630f817b82a605f431e4159820216aa0aac7310ea505463d187110341050646b8492825305946134113983228ba07bc3d7092d03662798112814b143c4ec406b8d021e1c05240078cca12fc003854f00d5022e04f86f480d7) (q (ReplayFast.packedGroup 6 0x4aa182c1dd03be16d214dc0d30ae20a6a007c1df03ba1f541498c95035219942da84bb001e122c265400f8faa07740ef85b5192a199414981a90976003c24084ca801f1f544cd81dd03be16d464a8665052606a418284bb001e12540ed81df0ca609fa182c6650da2123426542d983b6077c096800f04fd0b5e16c82d70cc6243a096c39b025a132a0d5c305034a06ac1834111837e04422bcc6810f3515962b88c128a4716142c5859a89b3178c28c4225844a2dfa036c00f00d9135622a844f0c4e125a08bc173022d134627685528993139c1aa43858d1632fa1a7c66b0ca905262ed8148869719a432a43498d82163a1a3cbd915460e845e6414985ca05220abc3270cfe156c0ab434589c21c9c3ad43298d122952157c6390ea50a1e34488d681bb165c06e40df813e037a092c4130245037607c82f3055e1bfc57e40218d3e0d3a00ec1d3006202243bf4017838a0372008c28700420d14008834b002e0ca400b8021002204942bf87ee802f1fac26c83450692005c00e8ceb0431007626484d90ba60074008839b0169005e1a2834b068e10641c2801687eb1a3c6304017802e136426484d50c9a21242a98aa505160bb464b438586960d141a384190ca20e141e28522870b136426486510b9a005c249834b069213542648385192e14c45e382ed18f2069422a43858792154a10cc6e704322f2c1d08a9e868f0084008811c8653047420e4285873e2ad210cc39d07462aa20a1c68f0669047e1cf8a92802f13241a28011068e0dfc08f82130286290c2c48017180e2c2a00bc345170a00b4109801709a208bc10c8b77169a0a1467a8b74850b0d2c5cb8597068a2e142688565187a17d45ce83f50e3d050e08f8213099200440a18cad180e08564c082150cbd047e1a3834506fe1f44350811f050a0e140a1857905421f841de8b2318ce0bf40e886930e7a235c18a82e90f761f143f183290fb115e61a3834506fe1f4429786a1023e14c428d8579077a0f1c59187b70c3e1ec4170855b0eed15e654b87b489132d042738c4e870b13541a2834906962e145cb8b8f073e0e745498b9912b2193413d8b0b173a17741c24285901e0f1c3d7834502861f6c59182a10496053e5c282a91615047e3f58347068a0dfc3e8853100021a841a4811f0f1a1d642d189e313c2261c0df845b0f721f0424487be823f047c2eb85d9175a1fc208fc6a10d060d1c1a2837f0a360d2c30085fd05c216b408f85a313c627840dc845708d60cec20b8689102d047e1a3834506fe146c35086830bfa16b4255834b029e0fb42358ab115da047c2488323091d047e1f68347068a0dfc01084d500220d2c4ac8595023d053e3ab87790d421a0c36386a1068e0d141bf87d10a5e146c2bc8523050a053c24281af10211b1e3ab8779068e0d141bf851b0d421a0c2fe85ad0c020b842bc85550aba156c363877d0782050c3ee477d82861ea2363c4ab068e0d141bf87d10a5e0d241a580d70796050c1dd87df03e606a464f84170926063419946c593e602d2350c347068a0dfc3e8852f0ff1187e2eb85d9175a1eca1c2c3f5070915fe1a2834b04632bb45eb8af307ee2f9a10ec21d046102ee22d80ba850b0d241a5887084e3063420e414382860a1c2bf81cd055609c463383390cca287412c86a10f9909c600882ab039a005c26484d1050a2f1c61f8c07041e1dd412c827118620f1c1be861f0d4320143f481510fe9187e35387c2850b000418784d9099217340088021023a0aac3e688050fd21ef430f867902a6327c0dd88050efa0a143f7457f8736050a143c5690d8d050e55f814308ae1eb435082870d8a1f343f687f90ab61e1c3e882a30e7a12fc3fa868f0afe147400047878f5a1fe40e4845706462f1c40280010bb619ec55f87ed0ab61284155873d0fd21fd464c875116250c5e18b8a888d8f0c8c29146c58ad21f3205fc67f017d0a1e35086c4817f02fc2ad82a30a3a0a1a362c7bd0d8a0c8c3e646c58f5a1364010834706960aac15d87e512c61abc54287cd100a1fc43e880010e7a04c403982e712861fd2350c1430f5a2b7415587bd0d421f9426c802105762afc1a3834b12c61abc54286c500e61f42362c1bd0fda1fa43f887d10002128405f832702a604c417386c48d431ef415587ad157e2014194c7e9025e0ca40de845702a60c443f684a1017e1a843638c910fd51c8e32983388e030c8463341438f5a050c2b48abf063e2b02152c1c5033d050e00e8011016a050a0d5c6610671050e1528abf0fd62b6c0a1414f86920d2c68241438a460aac2b383c5029e0c3c0a187cc829f1a442b382ab09b2005c26a84d1047a0a2c0d281a903561e2c60886350f0d050e0de814310162024391880d100e053c3c54143957e050c40988150707187c38a414382a6027c0de8349101a206c23e87010c3e2aac36383830e1a20640a1878a901b027c0de8c36854b2b74152827309b20084264834500220d2c29183c50dda16d408e81a9178e1b7c2e68245083e1df45338abb10090a96633802109b213241a2801106920d2c291823d051606940d482ed0f16047460885cd048a107c3be880d054a299c0bc8abb11492b7655f8adb8642319c2a783ca95a70c84560cc6707950b163448319058a322a55dc7cd08ea1fd2533cabb14ce036c5d04701813e1c0255fc571068e) (ReplayFast.packedGroup 6 0x24444f689468f03000443e82c712351dfe1bf83bf144d1df64e58a1c8ef70d941bf43dd8c5e0f723bbc105191117be20083ff17a517ae2f785eb09b9170e0c0859a8adf1a14140800f0c0615bc2e147738c06181c1c9413f803204fa3b8c971153d1da617e83ca8dd71bac635476581b629f23afc81d108231d4422474d90f2254404e895c8c970e4c18685570be51916322864b07251bee37d83388bf30ccc19a81a918dd00162fc84e100091cd628c85a28e3b1d3c38d46fb8cc20c2216ac55705aa16e426e46ef944e0dfa36cccc106fd1b0600a86c08dab16bc1e546bd89da182c2c38ca48d4b04fc0db451f87f2147a159c2b309b9117e350845e8d47191c2bd469b87760f2a34bc24514bd1a561648cc08d0f12a410846759a0e184427986a08ce720fc40e8115104119c60d9810c889b18bc22643878b7e0e1a336c5570571199e3178452803b0cfc02a801c8cb713b465c4135826a0432030c68718710176030805d036d18a6270840106a9183e200874d0d7a13222fec03d08290c6631483190ca917de0e4897c8bc717f426845df836e0bd420a440d881a28c2014c0290ec9017e014805e858300a4160450f8052143a291c0290a4516ee01487928b7300a44c445b78052294a2cdc029123d15be014856e886b00a421a43f380520fca2c9c0290ef515ee014859a8ab300a43ca43ad80520eb227cc02909f1155e01485568a1b00a437d415f8052057a082c02902090e2e014838a85f700a417d45018052156226bc02917e10a460148290895300a464644a580521e5a251c02918b5117e01485e288bb00a460f4459805230d220ac029181d10160148c04872700a433a41b7805206da11ac2e1082a08d42dd438d80521dec43d43878d42183a07ac88101e900a601485b8822315ec0884029863e00a44fe84a3094a0c84249431d98e21322110c22106390d061238074867b00cc1aa431d8d360cf217bc4cf12950976004873483cf00f426041d9807a047203ac2c905dd00a603a83230051075e429845d109d066e0988c6c81eb03d4456845d115103d622f847512f100a601484a3094a02360cd893c80eb00a425184a51a4d0106020846f05ed01064548459114d00a636c839d13d20ddc68589f5073a27a4014837113dd00a60148379133900a668589f5074227fc04681d70082079c6948029044e07540298341094612a41e580d700ea1a8c34b8c0119ee10141c38695134603d413a89d3050627320ebc9ff011a075c2fb84a909460f2c06b86f91371075e4ff80531a1627d41d0808d08ae00a408783410a02128c25489a914020f2c2a584e101ae106c4ea8ac90472276c03a81d90b2603cc35186a50ebe0e3434a408d811a12a425284d7072627d2046c3c9073a0e841a085750ce619b433386710b1227fc28081d7099e02341bc8375134a274428c827b0a1a26cc13a85df13d6074c11689c90a4214dc3b4876f0daa1b842c88cfd13ce16dc4d5408d93fe26a413d808d063a26b411c8990811b27fc280808d132a26b427285210ffa1dba046c9ff0ce619c4046871d03e214641b88275133226cc4e484e505061b8a046c4cf13fe14041a086730cda199c338835d0a3214342ef85210ed21dbc37786e10cb626444cf81d304ea264c29b808d0daa097467e859305e226ac64089968cb727fc28085df0a421dbc37089ff199226e20ebc3a1135216244ff8501073a15d413d81d706f227444d984e5045a196a0ebc39d03ae27bc1b889e883af162416c84d706ba0dfc27a84dd04ea16344ff8501068209ec4e781d70a6e26e43b8899c8eb71d6c4b0477189ca2a4466445df89c213944de44d7899a134c26b869e8267177c099476b80161e123b2c6910ef51cfe032853489e313c439f419b833624dc23289568eb7305c44f43258cf615f206fc47301bd0c161e8842e85b30c9418282d900da0c543f342d985b21d6c3e487f30f561fdc2a78c7d10051d6e1e287f6864b0c84036406380da0c94265405f80c6017a295c52b0a4e13723acc16b0c6631941f38308824f05ac093450d83e2323428680408e8b0344011473f8496315a1b0ccdd06c11ce602481010816048a287c50f0e8900460088a228e4f004452845c38022170a37fc0110ec91b9e00887728da300443e945bf802216fa363c0110fad18be008862e8277004409d45e9802217a20b4c01102d10ab600882ac8d83004439c42f580220bd2350c0110ee11a7e00887a682e300440b8437b80220dea21cc0110871197e0088c8e8bab00442ea46518022314a31cc0110e7d15ae008856a871700441c54623802230a230fc011143518660088c828bfb00443b545e3802231720ccc0110331168e00886228a8300445fc40238022008a26ec01109b9032e604896d0a82032a2cbc5a508820faa2cac1db03ba1a9a2c7c0350b261e02275c03306a1049601e812487c313ac30c424384861f1a0b2c16507c106462f081908aff0044140800f195d05f6188817c897707143ff41478376051a17cc29f05f1119e23c8466891b034466244818b5e270a16cc31f00db01b419182d8860f069c16f412d878a124a036c12d00da0c162ba84ca80db01b43fb429b85da050a071c1c901c5077e0d2823c80db1a4425f806c801f1f540ee81df0eea003a111c22315f5003e3ea829b001e0c141e5412b8cca))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab41a983fe822f019428b848080b70fb41f34005879200141be83c506ea0b642c585850a7e153c2a683470cea1efc35085230ee61fdc30b8ca300b6020c00689451936313412f86350ba612fc1f68863022e0e8644a891d127a0c441d0428597c20a145ea4347800a09cc1458005079209cc2a6854f0a7e16142c583bf18120de41be83c506ea0b6403482e105de1c0c25f823d0a6a17ac0d38393058e263c16f8083194600343e48497043209da163c2c90aae1fda13bc2c7126604c44374117800a09bc1e482730a9e14fc2c583bf18120de41be857500b61e6c64d80830502097c00680250c6a10dc222827708b20d1c5d88ae5165e2a8c2cb811717a1116629b8b2a84ef0ac4117859704ee1b6c1cf8a8084ef138c13b8355073e1c6453a8a7b0e76330a222cad7142e165c17d8a8f160e2dec08b8b82873b0ac451c42fb8562116458442c1967e0ac45ea425b97162e541cf8a98800b001434585f507920efc1bc837d078a0dd43b582d90aea153c67f85470b0a153433a87bf0d42279413f830f073a15a418a832d05f6148c3b985d30c6a1a7c3fb861707da111427f8c9b05820a04012825b0742158c36d8bd5073e0ac454046db979a0ac459b456387da14dc595838f89c60e3a13bcb2916622c54271827706a914de272822d0db5096e1f683a104b61c2a1c7c38f06a9096e5c7845916c62a3c583825b18be1bca22cc2b1073e29ca1d0c895126e1c5449e439d86fa25140024347845e0ac41a3422f845e0e7459683a114ed0e761ce839f14fd08be53c8b2907462cd210ec6030b7216fa002cd0d0a6e16d41e483bf06f20df41e283750ed60b64034827f0a9e33fc2a3858b0b0a153422c821d045e1f544f983150e0616ec0028219092e0fb44b88a3888b315342c2858b0a8e0f241df837d078a0dd416c82ef0bd60e4c28c862f08b21a9c05d411f971e047c5c2453787920efc1bc837d078a0dd43b58ca30fae016c5098083001a09fc67f85470a9a158c29b858b0726153c29a830f03e212fc18a86eb0f92125c10c87a48a6f1e7c0d482ef0dbd0d8602a853706c11c9e0d3818e80231ff400846e78ffa1c9a2b1c6630fb515862b185608c5300dc314460f806e183a2f1c53b0bc5131626286e68d9711f436546b588021ad231cc7fd0c7118663fe86188fdb011c3f647c58cfe1f1235ec2470d790c66344831882cb18ac0b247fd93360b623fcc07f00f6020416c802283eb07540fa465d8cfe1972371c53d097904f609e8534822f00d408b46cb86221b2a1d6c5390759089e11386e282e307840b847f78a9a0f2416c869f0c3e146217dc1d901fa0bea3d2c93d123a24dc1c18894895712ac3d288b08567069c11e416382c60aca1ffcbd317ae0ffc57147f5970a2b64585870f17391fce20e8421090e0faa2c7cb8b16e62c1c2c78ad48fe318bc22e47ef931e1a9231fc63f14c50e9622a84530806125a0aac3a502aa2cea3f6cc81098e301a3f5ca61173208e45f447e9892e124c221841c8fcf2e6454983a1171d199e22a84030ccd1f962c984308fc72c7c1588ba8856701b4159830a8c7b26dc31e47a588f211f44c243098c5e16aa159c26705660c2237cccc104a5071e5f48b3d17ba1be45304195838e121c0ca41258fb2049438d43df830e1e9421043d988ae03d41ec84aa803f007c1ef44ab895622d43f147c98f9210823f1c1f708da11bc45647e184fe302410c42af8cfa0abc59d47df81da039c0db44a7894e0e4a3eec31107051f6e0ee86690bd612921cac6a10f7e19041c94095812a0e523e6c05d1885141e5308b3d04562e6210ac2150a0d070e0e1806a8e7f08e41168a2885ff0bfc1f946278c4e0e4a099c747026508be3e685eb0a31085e1178217146d109639f84248fb301b40ca8197007a0bd23aec169089d13ae0d680990a81028e01980a309d50ab615682f50b350f9e1f382308d4b150401181b7020e0b7a09fc53d19fe1a9409f81b68d4b05a44264187884210740c384430925135e26b86a488c701044ba896f08c622aa020c8af008108d611a875c886b219c47288e318ea238205dc8c9118e232c46988bb01762342219c435086613721eac03714d104de09b83d48f0f17b43c34271892609c4247402187c200823ebc5670c350ff61fe8a728fab239443388db0212238a3e9c405020a10723e8c06d00451f3626e85eb0aae04e23e4c59708391b0e28485f28347068c00046a98ca21aa2163c00110de254c49b412f825e1b0c16345a7805215ec20f43d587aa10ba26dc4db07be169a07bc0f709251f1e27c8c3c8f8b1a0433c898a8b9b2c5c434430d8f2e0c32277c4ef0af617323e1c04d0ca11f062bd859308391e56285843288b30e4c22c87948f7f1a8430647bd820a0faa1c2c6a10709174e27985230ba51c0e2bd88488ac315842df8702827f004c09f47bb8a4621223dcccb304211ede2c98c888f67105408e825d0f651ed63a680008f67006406a47b18db2094a1b7c6fd06dd1ebe07580e5036d1eb604e88448f5717ac1c946c180261b023d4cbf506fd1e9e0948022801f0a040078393053217ac28a820e88eb11d4695479b8952083a3cbc53b0f2b18b426e46c180121b02253c4a70bda13723c9c47511291e3648d82e510f900165eb8ba9174a2f540028b5a8f17100455b478786d614623c2c8730002) (ReplayFast.packedGroup 6 0x3424249815d0e3609cc04c4139807e0f1c03c807d0172001407680e706ea14d409c81db0f063284263841d084204142cb87f307d6121421f844504da1e6209cc79914aa0ca418a86630996130c4028147083a083409c4147943e051c40285c10dcd051e20e8421020a008c130827f0ca6154c0c384c701321fcc4ec413184521e6419489f307c9042618f81968173343400283ed06fa0b8417783750a6a02e42d6803f078e068c0e140b9807e03b4073841d0842041401f83c705de018c002837d007e039c03e80790736132c01180610fd227643ef8167059e109c051c2fb11b101860ae831f0e3500fe031800506fa00fc0308c79135e2514347833b094a06a414c858080c3018401f837d00c60dd400280690172018c00280a281732c8c05c8535045227cc51688cf11a621944428131028d02e659189f3000202e44e089bf0546234c4328109118902e611480b887cb236418a82fb91a622143ee88c68147284c40a858080c300fc1be8375000a018417d861080c300fc002806109e616f466a4061807e1dac0318375000a1b8c59180a2807f0014031837d00c2112401f894518ce0bf432982730fee130c4008b1b052a160201fc06106fa018c00283e5007e279404188010d8216021f2c0610d1e0df422482e100c6001403484bf07ca02e605c8a2c8893112403080050c0e180c2a2444986fa01841ff880108421074224868d08fe1d8c3e083ea889301841be83ff0ed6018c1ba80050d1e1d8c2c084bd0db50f96409880a8387000446988cf038621920d1c001058214744ae887903862542030c06119420dd4177853507fe1dac002851080c3068c031837507fe0014177853508920744516823107ca32240308436845b08b44b8444985de14d41e58a2d04620f9464485a10b4a16042b8874901a62a341c982cf08920cc40db41a380c60dd41ff876b000a0bbc29a84bd07fa028e1e58a8d0b01018e031801903460764051876b01da004c3cc818d0b29068e05180630ed60df422c848703461bdc19485ce890f028c031876b06fa0de4002853d101d116605180630ed60df41bc8005101e1bdc24541a38c22068a051c0630ed603b400984590032002c09181d907da05bc1e080d706f202140518595090e047a2cac31f0fb1121e2438d0881472a4c0518b8488b3018c3b5837d06f2001422c853d0b1e0bba29eca4d091614f22a2c5b910190e2e202812281c300f4177868f067210142fe85c30246179443189050c2a1d8a031c0e100f20e2c01e80ed01ce001420285fd00c6008a21ec54510e50e2e1bc838b087a038400288030fed163e30185e68a8b251c48889d7129114de30486f6897b107421084bd087e151221ec43d01c2039c076807d00f20df429b85c70b8a00144068a2f0a761dcc37b4537883a041401185950f9d10f61bc843d01c214dc29ec8030b9d14de2d880e1078210f467f811f1261122e24584f3100624d221ec43d000a038407680e706f201f403c85368207041c08181b68a6f122c2798419126a041432787d0887b0de407080ed01ce1074082807d00f21fd40ed8022871734343fa40e185b20ffc1bc80e1007a328c39781d90106072402c80570716057c0c08183190a0ce4331868f05de0b7c68d820d082d06d624981b481c31c2c1ba8379000a038410d82fb087a08dc4088768887b14ec29c88930ee616f217dc68f05b2203426685390a7a0874591833b0faa0f2a10dc4f305de122c2de895a81c33434385837906fa0ffc00280690b62068c2fa868f100210f4252866d05f624c443988cd122220fc4a481c1043603844fb88fa85f716c429b86e30b1e0bec1ab41a385de068a385c3750a6a0df44a2837907fe001468684590a2313cc16c848b05fa256c1e586890c9e190419c81a50a2224642e882c50af615c466f4511836a2024229448b846e19344fd44599a1a0de43fa43fd8842122c21b83e6872b14441ca421b87fa1164385879b073e086a40ac03f0d9a09b42fc48138ce60a8c4fc48118a5631fa407c611034516f632787ca8a5713cc32785bd00da14ac1bd83948c4f1a24313480d8b8a31fa404c8090dc5202e578822d158d202629e8c7f09e61a242e0864106f61eaa29bc537006e00cc53548078d1e18720a5c8d910ca000446788850cf22b340a5480593f631fa401c64f02991ffe0b280228fef224c63f421b84362d2a2b5c1910ad60e523edc171184a337a2f3c68f073616e451945dd82020762085c0ff0215160614f88d510520a8445d429f853e0a741518902853f211c14f883485c70b8c43544338bce16e210ec60704390d5e2ee8356807316042194035807200d235ac1730d691f5e34286548fab06a41dd47c986ea1a6a3d3c5eb0b6d1e6e5398b07073e2c2239dc44509251c564fb87148c7718ec162831709251c660c886fe888b05a422980990f4d0f5633f896884c7098c22241b1836200cc1ea4035806200d453643578b1e06c41ab8b1119ae2c0a38ac7a30c76332a379c8b90ca10fbe1f78be68db72a341e543958d0a0e5235cc27f0a7e134222cc45917111ab65e98353167908a61148b908ac7222c47988ef0fba237a0a5c1bb029514de547802f15a9080e10185d488b32d2410d8b06817f06f405f4445840a137221bc4d30d710ffe0068c9287cf108420e847f07d50d1e29f871084bf)) (q (ReplayFast.packedGroup 6 0x1296434879d11e9120608b848082b3011c663815889031864267848083f307e4129448f89161292091c27909ee011c090812309fa04041fd848e89930474080841707f6124a25eca15148228f43078a48877328245208a4900661c7a0c7c1af0352063a16bc4c316c107de1dc837e807f125c0fb82d7007d12c608c811b0d51036606c86c90839056614a8619052619bc335857f01fe0562255c57f052d129658682a9170d122e5868b9f04662912049c09319fd121e5be8ad916ea2a4c5ce86b51709110e221837e88df031c36a421d843a21220abc5db02ad119e1de86ee88c72fd42bb8a2688c303341dd44598f8a19f4341898c819b03343a2426788e2099a224c33d0f49110e2dc857307250d3e332834e85af0b5c5e9442b911220bc47788c107aa23c2214c6650a310d2e331834a845f25c4117442789521bfa1a9c92d06a50c161738430831325c418284c909ce24aa0c1c189030606da20fc6430b4a28fa192c8eb117e20b447688e90abe1894192409981320f2c67c836906ca0ee42cd440587ba12421fdc4c307e332e4134429189861254621844308820a42182c30515050fbe1af83e780da15442d1865487c301b42a886550cd61cd21d7c3e109d213945ed403d8cd600f216ec2dd15590eb64a3889908e624c216ec3ad07f60b721d6c3ef17ad01f6020807d08c50e8e33182e6873f0e7c235846f11290e7e44f8479126d0e36231846108f222da1c5c51d0cb907de25581f686bf0d7c1bf42d385a624c21afc367079504464ae88a112ca0444494435396820aa45eb42a591aa234c41488bb0aba0a9211bc60305fa16e411b42f9908e22844b28929037a090a05ec83b127a232449c88f9121a19ec05e82f8817f20ec4648939125e02fc44a433d927a2254188891c86530f8419e431789e6152432f8060860b0e7c59c40df91aa234c41488bb01be2212180c3ad09a10bee5a0835317ad0b9e334866f094d0b9653e8b2b073e2cca171c25f12610b761f88bce85af0ac453e83a31679088e111839f15d610045f142d391f622644a4894701be20fa165c94d11f622644a4883f0e1224c214cc055068909b64508965062224a2134c62f08a9060647c888f11ee027c1af41318a020604098426788e62232098c5010261090e04f8c688453036c52e42278446036c50c840114c9088e3c58a6e8437296c06d8a9e842f20bc40f88330fba20aa0f4c0970e29077647188e7110e1f7446e41c3836613aa0d6c7dd118505062718226824b12c45038935024a05020d1ccbd1885067e2e085c909b9067620e842b024906563ca84dd0bd21f920c3c5670405060613384dc82db04642ea415f89221edc26a415d883a0f9c507838c8207040c15c414b86e61a6a0a0c3050925039e07383ae82731a0437a41318c621372092c41d084210a40a041078726143c2f9405f80260054369805e80bb004c0b6805c81cf085c07340ed8dfa2fd4216842f0a2a26ea074c55d033d039e1118a2881c3041c18540b982060aea050c66d0d9203fc20d4099892e32dc084408589261ef420f40798c0e15ec03c406380c62cba041c5b909a101f623388b080f318d43b9406397b62f345b5807715c900d601a81e880c3191c32087aa80b306b4393403f892e07dc356403b82d21152002c00501d2001401d8083007e1a3c25f8cbc807f0014074803e80af000409c8001118a0b94432403f807e0bbc002803b0ed61b1201fc00501d2001401d808305b21dac2a083ff197a015c0e483230ad212fc0af8663131e10dc15d403d8f0e168a002c37906fa00fc01e806100b2001407380ed0715018601f83750d1e251403080e701da01e407086f680c300fc1ff84bf03b1001601f805901ce03b42fe89f31a1a00fc02c80ed01ce17f403c806306ea038404c82cb062e0b4c01e807d035a0c8c0b7840507820f1c06b83ed000a132c30e831f0046198433287d9032a049413f80850172146420385ab04d2137426f80610175026607680e70bfa00f42ef87df030201b203ec1dd059e177a02cc03f007a0b643b583ff1946020c0ec805900ae07244f984bf063e057c0db82ef0cc619943f786c10fda0572030c9c7136200cc050865906a900fe1bc803f078e00fc030807d0a6e01f4030803f0dee00142c7407d86fa01f40308099007e03b4073800500d21844170868f0c1a17842f28777012b08c421e407d80c2293401f4061807e0184177806306fa3434098406180c60df401f818700c229543cc866302621e0c1218315098e0b744c182d680c300fc1cd82e1007e0f0403c807d01320dd429a800506fa01a413b84cb012a1f7c2a082cf00c2052c68686a6830f00fc0c3879904e61df20c3c2e1007e02641ba853500d20e6c13b87fd078201e403e80950fbe150416780b8812b33e40b48095043104fe44e88a5112e22840ce88948133026401f813f0ded057666f830104fd051e43e885d02a221b209fc03f06fa03b404c80e7000a04fc082858f083904fe002803f013203b4347837d149a04fc07384d70b1e2004210841d08860e3209fc5e50bcd04e617382e2817309843664099827200fc1e083c700f201f405c800501da039c04c879914aa0ca44f986610996086c139813f0e76108204cc03f017201f41e383c1000a039c1ba870514aa0ca433184cb12ce212420e842107a2) (q (ReplayFast.packedGroup 6 0x5960af800f06420c7c196831504e609f413c84c308de05946598c42829f053c10d82a90eca28a20afc00f04f20cb4139827d08de057a0b8c7a9093105b60b682a4806f20a4423838b006d05b615580a282b7056c42040af815e234a01bc821006e21120adc7ad103904ce448885d13da227a091c39f075903262bf8292817331dc60d886a815f233441488d9159a11b45334047891e05b452e82a9145500de0df84b4801f003c63086610cc60e6c21b84c307ea00dc13d84f704de30c461788a30e9e32e4062830b008e02bc1778c071886003452540af8e3a3184330874f061601b4617839b03d619440948074815712b404e8755026621aa03ac2190891011e01b800f04f61d3c1cd806d09ee087402381230962132201bc06d001e0e6c10e8c610cca198c21b81cd07ea01d406482ef02b609d405580af01622874036854106fe019407282df0d4a0e5401b80b882b709fc0268c31185e056c29f8091018a05c413540c9801e0e6c630866509860ba412980c904ea28740af4183813a217a0b7c90b10da27b449340d381a6227c188896081a7000425680d30eaa1d4417987070e1a0a9c3c086cf112103d64aa8923129e1f7444d40c9839a30c43a7855880eb003c03a80c38162010a03ac00f07ea0e6c261843703060bbc036821d18c2198c13f8c2f02b614fc06280c900ea32042a980c302e20bc426f802500e2228c177806d05ae10c40b784b10d3a101c46980f504321ab20b7c12102de0d4c1728bb903ca1b7438983128307318433282e904a62af40ad827501622874275415b9862056a0b0c04f0c4500de1b6803682b73184330827f185e1d3c29f80911839045e0948c7a801f003c036821d001e01b408b411f879e0fbc41d411787960dfc1af83b70d461bfa05ec83b12720a8447c408585d21be202ccc0904fd003e007843709860f2c04280bd05d6045c13d84f704de269c60385af001200346218059170217dc68781b5006d016626183cb04de16bc27b8c070012310c006827b086e0aec08f84bf00b2277208fc4f7079616bc65c80e9053e047c2244117822e0aac042811b00ca0dfa08bc0bd0796343c0d181c9017a0bac04283cb001e045c3a4811b80e20a9208bc3cb098625cc21b84c300da0dfc0fb8cb30f42045c0db827505ea056c0b0804d07d6046c0c182dd145a163a0d1c0bd05d602141e5800f03461d240b2c07101d3219439481650ac6068407488288347021400784c3035a310c0d1801319bd06b605e800f05d60f2c2d782751a1e0f2c2d782590ae21cdc26187a105c60fb404c84d50a1a0004160851d04d9068645e8165035a220a0b6c0db14fe2ae41168aa0817b02141e5800f06fe0ec45fa82ef0d1e12fc1e58749029209ec2c0811f0179054611882d2829301c406f88c8806f125c3ac804107c62bbc5af8b9917a62fa453082310a061b9401b8220810b0f2c3bd8084828f125c22482cb00020f3c088808d08d603bc15085cd09490236000883f109620dc40e81491089021617682e90796003c21b84c30be60214332866b0ae2110a042c2e90796021413d827504a616bc36c4085801e0f2c04684c305d20bb421b85f300da0dfc0fb83b106d2330412984f704de07ac2a9853b0b720cc40818003055a01b42228415092602140208219067a2f02046c00f09860ba4176843704260f2c2d7873704de0232071c44900021f14071814701a627b4238891a81c721dc44f892712c206ec04f8a9481a712b40a3875113da1c3448d88910342242a04cc84b108a20840a88838811b0f2c3a481f10556034c1bf87a10b3613540e4808d02da1f4c3f9408d8392026410c80e3011a1ab226ac2e307da0b0c224849d873a086a215c03d094d0fbe49c88f901d30a8407443e185d230821eac5810fe9057e17487b0801f003c344815f0cde19ac221415f80da15442a4868902be1efc1f787a705dd0d9e0058c0682bf0bb4174815f0042003c3448339034a06e419182e10aa201b41bf835f07de127437f813108ae16dc3e085d7021e0d9c1e7c0011202227c4ae893707aa21121b3c4af0ea21d5c3bc832b8002129426a8681065615742be87611086188441c415f801e1a2419c81a50646057a152c58105490d961a583e082cb10ac471415f86fe0f2c2a4806d0ae60d941d8836707de1bfc0af81650921003e00782750da9003e2ca83ed0d120ce40d4800e8043189c242834a801f0f2c3a481f10b5e09bc2b885490aa218dc036837f0ad60d7c65983b1079e1bfc3d5800f0b1a084c2cd82c3043625c41ce80211681166e0008597906e20744f688448b2b0c8c090868906460f2c2d7874904de098402683cb00da0dfc1af83ef19660ec437f87ff0921163e5ce811f125915ee01380768aef2bbc3878bea852312dc25c82908ad30c9c4d0455f8842105c0808c7a8347130c0d142b1964a0ac45d745458dca00dc1aa40778a7a0d545958bd716d201dc5e5435592e20d5459988b3160114f6563897115c507be60481ee8a6f16bc3d18a8c8a23001c3fd82c28a1b28145be44eb84ba0842258c74f09621c6a273c0f50eb50b8e24b812104320b8a0b6c11b02d9139656283ba872b108420e87e90a190e365c289711615087621b84c3043a1fda021c0431a2203ec07e87ae80fb15242a883950e310106020838d00f9135643c879d122d) (ReplayFast.packedGroup 6 0x8404183cb0ae215b434b80050426092400382d90aa20f2c1bd858d07660eac161827516162e345c28b9b169a2e3c5b281d3067e138c281836080431c04041800f064215242a8800501020f2c16c8249048a01ec3a48689050e0ba419181a503520eec02d827f002a1e8c2808127090a1744215802080b70b6467286c680430c8c04080970e2a1e8c0f3805b00420b4a040c0810009020e1ba800e80eb130c0af407390f2338440e402b83560c2c31682b8804707fc531400f80461cf401183c7001e01cc015860913f61342015c073001e02440118ca9001e008c03985330496091c10982d90a360ba463382fd01060c3c1398315077a0dcc4ac84570cb613140158075059611fc07680bd0fe903b628d812a80eb0bf422b83ed02920002015c42308ae0c3c4af83ed08fe04dc08e8025058604ac03a8a8b005501d603a897106a21c8435580ed199a2c02095c001037e04fc17c809f037a19fc4b488ff08d2241a06fc39d00eb2d6c5b48d01179101ce380802280572a1c35b8aa68047003c011807300ea0c04109827d07ea13444fd81cd0162035c13e806d04f6039402180cd07da1f4c0b0802a819b09ec24b808d82462f4c2bb8b3c80eb01d4039827d001e008c268853b09da28bc65c80b3015a01b413d82e1097e0c0425186bd05d227ec26286630cee026c036851b06e60f2c4b383bb019a023408c841d00020f3406f87f502b61d34358812585422402046c001011a037c358887712ba24040e0872480eb008c007809100e6008c03a800e82230a4c095829480eb09f403682750a360b84268843719ca0c0468882e9048e0ae42628003079e01d4268853b19ca13b45178cb9086e0dcc1e583bb035e06cc611812507d210ba03ac4590002037c06586e9022101ce039874f0046003c276830109a232e417482ed049614ec29f808304fe0c5418f807480e7008c00780910046003c039824b060101ce011800f00e60c02076c215029d037e3aa87890cba25ac30040cb908a212c41087dd1071020e26880830a7e0cbc13f4073801e0ba40118073062a0cbc18f80cb09da134465c8a2f01060f2c29d83bb035e01d6611849300e9032e1b9800e817f1d7c0004083886e1b0c041407380e6003a048c60b0c0a020a01fc21904be00fa039c0230d71010600083cf0d0212d43aa865d0f1215e448b402386421a2419c802304ea0c8c0a68cbd04f606a4007804100e602441758d110f3e0a4c1ea409189da120c5fd850b0a12189c27283ca80830c843448339034a09d40a683230352069c0dc806d0a920b8417682470526022c326864109f21bfc0cf859d0d46114400380411731022e03685490a3600041e7874b011614a41f3408b80021a04276845716761d5c3bc805f007202940ca405f91fa21042be895080471a24007805f004601ce32087c68047003c02f80230d120c841f3850b067213b41a780730696189c18c81a9029a0f2c00a83bb06ce2492039c4ed194a178c30487d68047017c1908689067206a40d2814d0c6e003c326864309f2120c175802309e209bc5fb8c870012003410782b505260a9414f84868047003c02f86890c8613e424182eb064209fc03984ed0a9201b422f85550dfe16342fa864d08ae0ce40d481a70372053419186370a360f2c3fd8749091a0244162816702c616a40118859004a12441f68215017e022c0a78189043502fe41786571061024666f800b00320ad408e80270b0216c41ab83b901be096c2ff878e80bf003c1768247049602441098529064209fc344806d029a1bfc1f3859f058a017c10c814f1075024619086890c8613e42768339034a053413f821307960dcc3a4851100da04c400a401b80361082015c09117ae2cac52d84e9005502464b884891451022e10a82c2802b1d2413f8cdf00be0052039c72b051e128a02fc9f11995005604883ba801f003c1e3800f0e7a319c13c827d04e60c8418a84cb02ae0054175815700c6017c0384063800220a4432888511aa236446381c10cfe0bf446484570115017e175800102ae319c187869305920b4416785b900be0fb417e847f043a154c22b837f08ce137c03283bd01da0a040658407037e15ec031886f00e602fa031c39d05f2147403141bf9042212c423883d078620ea02fc0010242173c0f281f7037e074402f847b08fa24c202fc5cf14ce017c2d98a2d091507de425883f02fa11dc41d41e588ce32cc14880ec80bf21944e2805e83a321f44b288d9129a01cc1518115142906fe42e8885114201cc15184bc82fb2074410884b107219cc0dd867902f9017e0008829110a23644638679037a05f200acc67062a0c84139827903a21a4c39e82ef05fa08dc1bf860d10020ef41ae8bf50bca144c14a8071002a097402f83fd04620c920abc21d05d22efc1098157000106de486886f112a24f435f8930836b11dc23c88a482af0ef417e845702920fb44da8d090586055c24e814e82af20dc41e8839108e20ec0ab8842829304843fa8149029e086c17c82270cfe06b64398899124225340e0808a8293207441b882110961afc41f400f801e052413e8c2f018a1d3c618831f065a0c5419082790986057c621816580e2028a0afc2e90ab2094a0a4c16505d6057c0078321063e0cb4139827d04f205220d1c88511a623641c188c68293130c237820b0291)))) (q (q (ReplayFast.packedGroup 6 0x9fc03f807b0a7e134412882110fb60b6a02fc0410f9610dc26183350cc2198c19981a7034a339465e827506160aec16d821104a20df412740418f960cd433283330352319c15585f90d5e0a5c0f8825901c6026201ec235194a039a01bc6b904ad004e15c8163056d001e07d802105c2001c508871704f609bc054824b05d20a1c0d28c87034e06e408886890a920b6427a8013007200f405284a680270d3400083cf023e010434084b50eaa1d443a987570e8e1cc43bc805f00d602e41ae83cb07560d9427080010bb21a0424d83ed0c6e115c24283a901560cac01787410b220a6465340078026001c07d802101f20ddc01b406f827a14d434a8424806f0a9400282bd05c201c416480010b020f3c34080b7148601bc01b40f9804213d42a482d9002617ac045c371079614dc2b8862680270bbc003c287034e0ba4344854905b2008427a800705ce0c1464e86c909ba0f9c1e98404800f0a1c0d481b90d12008427a834d000e0d2c1a783e70c4e133c31c8001079e047c076868102aa0e0403b400785d203ec01082e10c8603e40868013000e013e1bc8118800f0a1c0d282e90d12152431b82d9004213d41a08cc1199e1a1c254804f09ba04c41e5858d000e0eac5ce8b9b068a2e32009c64308ae0a1c0d381b90d120d34162808b079e047c25787530e620ea404d8cdf00260de43438252821b03e432182870352069c0d2868909ea0aac31c810d10fe16ea086c11503e207ec3c28359080604342d5866f0ba903e6321868909ea0fb41ad8cb5001203e4343811986ee094a07cc4f507da0d6c012800d0a9609fc10986890c6e03e408ac749079503e600083ed03e20a3c2cd81330f6e03e408a81731432036c56c411594de2adc1fc8aae81f7008427a8b43009221d417e80fb02320c8c2258a2f010503ee07d832f004213d419085530b722d0c21b8315098609e417e88750092047408a82e905a200142998164822b17cc1b8813681fb0dac21640fb8042012407d8ce5023903ee01084f500920b8408e8019022a154c29f827f02b2012426084f50aa614fc00182d9023a03f439c83fb145e112c07d8b4305fa043c1b88077085e06a419c867700620f3c039819b01e904560108b4305fa15241a5834f0d12189c1cc8113867206a403b4105867206a413586390be2098c17740ff958e2bc450c823f15d103e656f8bbd178a147c59240f1859a16e2076cd2708b611cc44e40df808a01dc04181af0352064c67240d585b213d41bb87be809701dc0c7804b019f04a404140c98aa6130c21b84c5019e004205ec2830d7502de5858b9b148608cc5ce8ad916160a345ba40ad86e214d204bc115025d02565778beb07f22f92041c2d906e211841e5407d889a113c103816880ef0dc434d40698baa084202acb6516fa2e3c5ba80dd172d00c65be8b8f15262e645cb817906c500860078015049a001200ec6450985006e450896508fa0be200bc3af0e65005601080150a7231fc0078005001e092400b801505da006c00387f48037005c00a800f00fe015433284bf0042048408e85390cd6006c261874302260ef40944017801e001400780210106020400a82130492091417682e9019203c415585710502199425f8437145e339407683cb056e137c63382fd04e6005c1f6806907da0a04203801d00622cac53e803306a9005e00b892d05f5005e090801680ab091430d403185522f3c5e48a9f16b62f2c1a1850500aa00c404481f480d301dc29e8c510a8a2caa02dc077002e31440d88b2a802f0b9462881e300ee1b5c1118c010f222f2200ac00f002a0bb40024015801e1d9c0418021086e003c04082e1000a084c122809710920054187827d04e60a541748315063e005c3fa80bd086e2124210845707da016c1de80d5136a108c68480de80b7000405e82f901960f3c1508180802f005c2d882ca802f005c00082cb028e06dc0fb82fd036a125417c843f0542088c4838acb0b9a2b9a00bc41d00f9005601084371092025c007800500fe01ec1228083010201a41708c6705d20f2c3a48095079a1b2400080f90842115c31d80150136016c05681c90ff2041409b80b70f6a056c3fa80170249016e16c805b19ca118207ccc67086e2124034808100f601fc04a86c900021f141e6874905b210f42d880bd00e6049c07c827f0136033417a80ad097e07243fc8663032604144b38457016e1ed425d812481f3319c13a81e9002a18ec10c409598ce107404a40d588420ef425b84b908fe057204bc021086e2124007800500fe01ec122808301020b6406a86d10bba32c40568407063e01ec04080970fb22eec0e5869a81ab003c002808100d20b8406a827d1a2202b40c587f900360b7463382e90879025e13f812b012e03fc3fc40d5801e001403f8245004210dc07c80d502560cb418f8415076a024a095c1e904fd03e600282e915790356007800500fe01ec122808301020b64010806905c203e41398295065a0c7c20a812103b206bc1f68019026e03541de84c909be007413b40f9801e001412280830102319c1e583bb002a06bc0d486fa803b0b941ce8bc9174a2a7c5e78b5b179603e400e4127908a25dc41b40c980fe1fe413080c881db07bc2b24091863e125a03ec231059500861cd82d90042020c2a8819100fa1c6426c837b15a50086380800f0102) (q (ReplayFast.packedGroup 6 0xf3405c804080ab115c2018119053a015201cc27f04b200c4013802d05b2005406a854d0a8e0cdc6338691051600ac177803306b217ac15e823d034e06940dc8585015a0dc43d582c70c2e0b7c00080af016e00e420d83cd0082056c50180db1536288453740398002319c22b863b01320e8409580a2806724d420e8585092611043d5403181aa162406a83371a220e4408782d90a9a151c145801500560bbc2f582e1047a069c3488c67005a16141df87ab072e00c423181150a6a0d64205841100fa139c3f580fd11a500c613f85f105be0c0c66f402b81aa0a2c1708c67066e00b42a3854d002a084c29782e9006200ac0f5826f04f6090405f823d03521bb40d381b90d22319c19b857505b216141b8803900ce00cc2ab85bb014204bc02f403398ce0fb40d5803308360f34000804102b6112407a80a5147602e408c403385b2115c24981250cd211141c08033019502fe348837f0abe10740ce85850926110401481068057035434883bf05160ba429782e1047a06a40d381a50372319c19b85470a9a005416c825303e204541b880bf0072026c13a8cbd19ca1bb401586870b36185c0008133074203d424f8112817f035434883bf04fe302416c8015051614bc129811503e200c4174823d034e319c19b802d0a8e15342c28371007202fc33685bb060604a405040bf84fe302412c828b05c208f40dc8c67066e0b642cd8001026602fc132826102de112407a86cb013e127c4b0847301a502fe11e81a50d22319c19b828b017e106c09a80290d66041205fcc670c76124c082862b074900c606a8691077e0a2c170823d034e06940dc8c67066e00b42a3854d002a0b6408783911a220e5c09c826f18f6344c1208159020206ac18280bf0822113c00084e70892032c09e8030817f157c22b81290c2e000405f83a100aa04f651d8118827303541df8547066e0e441cb8d1105160ba4297823d034a319c016801505b2094c0f8811508161044227859b026b000409984e7014a04c653080db156504be3198492815f080c057826282570a7408c412788e211f444f4125872614643174037840200da08fc09308290466447890111ee241c04f81388227034c035c47300d5034e000813302de054c19380cf02fe10ec62288771212087c14440cf800204cc0b780d306221a044b040b9830601ae23e89608067000422480f50066227c4b08243124d00ce257868100d61d2c3aa875302aa13843a3873101720e9c6718033063a1db201bc58b0b0a0efc3d580cf0a8600da066c49301ee0c22057c3db02690256238845b10ad012e29287f0805b03540258095015209ec6338337092e048400282d90b12048c08a802c812b00540258c6701aa0cdc24b82d9000a048c04a854b0a0e02ba04ac3bf0b12319c19b84970242001408a8071119203343f0404b822603542a6852f012a34c413d80a904820f1419b81210246125c016c04b17a629845f48beb15de2d7c37284010059025606a8113002a0b641e283bf012a0de419b82e90242125c06680010fc206da04ac3c50b0a162c29785470a9a094c0f881150a961cb41ad83710016003408c823d066e069c24b81230f0a00e43db80948233094c2c2858b0a8e153410081f90f561e5c66f41158b0a162c2a3854d06fe1dfc28b84a70d3e1694159830482270a2c06ac015000d02be0578000802b0b6408a8117002a15242a8868501aa042200ac0150a620c040a140158c22200400a844b18ce1a3c0894115828604542a780d58a921a1406a8020822b0b6408a81178a9a151c1c241158536050c010854b14220d1c13f411185b2180c11b821d0b7214ac1e5410d91aa236445d88850e1220a2084c6a10c26149c1c340fd910a23644328475119d03e620785ca8167217c43040898b8219043238426810f021c0448b6c805b00b405940ef879232ea055c661015503a62f680fc81cf14ec20f40e3898e136a070c62f0ccd037e34885a6819f078416a40b38a060882055c66b05fd02965498b7d02f22e6201bc5eb006d020e1148aa080bf0ae407082b68097089407788988083226c44f809d10b900de0e182da802701c410c843480230b6421c814a801f1dc4172400798ce001c0078011004213d42a9853b145e03ec225801304f6012c0844013800e003c008802109ea154c29f8a2f01f6112c13f854b0026037c05981850806020c338807680270044010800f09ea154c29f80070a7624ec21b84c30712004c15d811105d20ffc299811a80233214003400f8646001e01b8c67000e130c21b8533008213dc13785530a7628446038d0d001e00240068333066a06940d486630616004449f8c4300ae18f40744045842e07742b181a105421f9a020c00718ce010401b80070a66319c002823502d9001e633800703e500de6338037004203ec00382e909ea112c2618437145e154c29d853f002606ac02281eb0e2e02a408883cf00021f1404180cf06e20f6420d8137079a02ac07a404598ce00dc0038041804213d42a9853f145e112c13f8ce5008a020a01bc333034a0cd4330803704de0c2c3e581ed1972010421b86650cc606a40d38c6700be01dc05282db0796052c3e483bb19820952052c2bb041a042c0a8405f866606a419a86650cc21f2c090811700ee157a01bc0410f960cd43318333034e017c21b84c3006e) (ReplayFast.packedGroup 6 0x9e4388800d062a0cbc2dc82d100e2018a006c7110a7613d451784c30896001416c832f079601dc2dc80f10b5e06bc168830d074a01c424980448017001c18f82d90012002c296854f000e09f413c83c506e2045c25985d3081e17d42ba830f062a068c00287eb00aa03fc0ba80b3001a004c51a400d904a208c2388826801716241e28691000e0c5418f82ef0a9e002427a800b0e5a0d6c2e7800d057a153c2ba800704fa09e42c283f30045002e0048359000e0cb43488315063e002c16c800909ea151c17785eb057a153c2ba800504fa09e42c283bf06e21eec16380230e72097408f875d09ce0052005c54f001600245a182d909ea151c00382ef0bd60af42a7857504fa09e420783150d220f14011858506e20b1a011c0050146009c06580b700270a7401140098012008400982d90a9e174c08b40138042162401083c5000e09e413e80210a9e151c00482ef063e04840058005009a0b642a685eb04e600842a3854d0aea00141bf8123002601042404013800a0dfc032802c80170f1424b40098042151c2a78007000a09e416c80090a5a0f1408b837f0b7e145c18f800500e20f92004c0210a8e153c2a6800704e60b6417785eb063e1a441e280090ace16d438182c9040a1a7c06680128013008416c854f0012002c2928583004a1a7c009c029082d002e010854f0f7600240108007078a0c7c17783ed001600ac12e80128057133c3488007063e151c2a7854d000a09f413c82d9188616141df80710f56150c315802a8027161406f400b8012001c010869105b215342a382ef05c2187c3d5800b000e151c16c80050d3e0efc1e2831f04fa09e4019810f07220e5c2128047002500ce2a780070a8e0b64348854d063e00ca004c007063e0b64010854d0a8e0bbc2f5854f025a012c010854f000e0c7c096869105b215342a382ef001218ac2c287aa80130084003831f078a0c54004400b821602aa004c007000a0b6434f854f04f2011c0b2400780161f2c00580070a9e008400482d900c2001c00580090c8e153c2798c67067206a431c85990115018632085490ade153c010864709e601f403085eb062e2464037828f060e0ce203ec6410a9215bc177407996320d6a02cc25704a201ec343400980161f2c003800b0c8e153c088800b0a9e00841bb80790016153c0108059000e191c320854909e60b6403e819906b60e4c004807f07c101f616c800700160164044804e80f30b6400384f30016152417785eb00c2153c010864718ce0ce40d3807906b6174448c800905ed01e600585490a9e001c16c819f0ada0f2a02cc00b0f96002c2a482d9000e153c01080a9033e102425980590482092c4f2827b04de191c320864d18ce0ce428781a508a20f2c1d5807916fa2d9c5ab8bb5178602f452b4079832e01e4112807d173101e603c808315d22b3c5788ad1017a2862041c17700fb03b444f407998922d7c5ee8a610d762fa202cc00b0a9e1f2c50880208017001c02c800b02862012037c54b015209fa033c37706f2095a02fc66308510166005800705b20872005c00b0515011e292851706fd00b65cc8be916be2f4c5308c490281003e5cc8be917ca2f4c5778b3d07ee08b2005c5850b16002c00382ed0e05002e00385d305b2001c2a3800b004a269c20683bf001e1eec2df833701d212cc1e2841307da3444002877f00e200ac0ef844e8057001427388290056011c11780828017001c01283370015009630485870b0613ba005c00b0ba6001a005cc67000a151c005802505b2001c1df800f0ac216fc01683710812103c26c82eb047a0694227807909ce0aac1048cbd002900b6012868b05b2158400386030726151c00585bf06fe145c03886170b5a08f40dc88c911a6099c02c40258f76001a005c05f000e13ec012800d001628444f2826f04f60fb42a384f305b2162c2c283bf0a461c0c1cb869f09fe0dfc20c846306d60fac5c085f505d615d401682191191017e00384fb004a002c50889e504de09ec2a384f305b2124c5c0837f0b1616141df8523148e118c381869f0ee613fc30b85f508ae0fb42d682eb0aea08f40dc802d00b3234c15788d8805b05c44ef838f050a1122011c05500be008c5144015806200b2007cac300b1001e00a800f0a9e001a016c02d038d017e115823901b62a0202acab519e62832020c01f030d00e62a68547074606940d381a9193a051434f83dd12fe038a018c131173100b60188855005a2142018c09503ad00b6232885a8057285c247400f81aa0054016823d051606a401580050492084c29782e9048a3044018837905160b8411e81b918ce0cdc1f6854d0aea0b6400b8935083a036422b849313b218ec1e680f700020f4434f84ff058214f4158838d01961124020852102e6033c08c876d001e0a0c638827516e218a45b44031847a06a41458005048a30441248c67066e17741c881e71a22337c31d8379082d00ae06a869118ce0cdc145802d0a8e153400a82d900560bbc0188c57142200ca018c2d901aa15342a3828b002a00ac17785eb18ce0cdc0168031007214942c1845d0d3e18bc0148493083500e606a85470516005401582ef0a9a08f40d4803904ea1bb40378337005a0b646338691006200cc1ac80b5011e17ac0dc858506e21eac163861703560e840518001019603d402a841b0a0e))) (q (ReplayFast.packedGroup 6 0x18441bf8257057e08ec00c825d06de015a018c27b09ee1d3c1f84011801a008c00383c10102009c1cd8799039a0cec24984cb04f209f40178661185e024c09483a50f85003601180070102009c001802106ee004400a840f0806124c65c800110b2284400680a2805f09f43a7402393e6001c04080210162201c0178001063e2844011402f81f2193421b402d803e2872015cbd305522cf2014c39b0792007c50f801d0ef9009e1e3800680071534001401f8792007a012c2130079008e1e4827f003f14fc139839b0aa6000c3cc401d8006154a00dc39b000d00160e6800500e230c43a787cc803300645128b21163a014457b4019922625c452780a716a1005e0008256802b073432487228027062c02140098782001a000c3c90026005400083c90e9e000c0108b430e7201241e383c1002e13f41c884c119fe0064137839b00da0f240048bc117be2f945d380dd16dd00661e4800304fe14fc077401784f2005a00ac0c3000300041e4801386ee0082007c4e7038d000e27a802080030064009800f0736094c0f883c900420b843888437143e14fc13f809b01ca03ac058801500062f1c17480008033003c13e801784a630c417483c904fa005c0628c2e802f2ffc10885150039005616481028027319c0e7800f04fa1d3c06383c9073601d2000c00b019e0004099816f02a60f041e48001001604cc0b787c508762504480887712ba258448a84a10ab603040dd8568801f09ec12081db04260f2406b874f002609e425884f7002e0f1c1b8801904de32e438884c30eea18c400780e10836139c106801515662bbc0b9888f18922e6200acae114b22d6454e8ba3176e00bc0ea808701e6005200cc2790299003e249840301c20e9402f8669001d005e00984210026076c13c81eb18ce1074258814d0de630ba00ac33f00a61a62009c0a907920082008c39b092d003e22a866b0249002e00781270015003e49e8793126d00361eb873f0c7d002e452847312c10026261844b089a139a003c0070642002c003800d04f200241768066801b0034003802104e6003c2d78b230795003e00382790012002c298800d0042130c12889450f710036004800b05b2151c298867500120bb4005c007001a003c009800b001a004459140138016001c0048279001a00440338273079616bc1f68213063e0c541c68001079e032c224801b038a0a844478473023100460098020801b00340038b23063e004400582790012019c4028213092e048c5778beb167a2f4c2f789708023002c003827900120034033880504e609e418f83151646107421083cd01ce27641e583df0b5e1fd4039800101ea02741e7400d80160024003827d04e609e418782d905c2008427a837706f20dc4388804f099a134c29c81f1063e0c54174832d065e16e42eb85f3001a008c23782fd08ae00440db80008023000400d817d0cfe06b41a4887d114a246c0e08096801b0d6409d813700ba01a2005c009000e002c16c8011001a003e18f8120801b153413c852f04a2095c03f82730a8e09f401b81f1001a16142c58067078a024418f82790a5e095c091807f04fa09cc18a86df0b7606a401c86ed00b200fc007844714e1004616c854d0012001c13c852f0016094412b807f04e6151c13e803703e200342c2858b00ce0f1400a8011082e0c7c2ee4011821e0fb4297825706ea0efc1e2825103e201fc18782d908ae0634203827103b20e4409d8011072e04a436f8617037200043f1816f02660b043c685fb02f500562a68935083a1f0434f84a901ce110418d84928017002c00383c5002a0de4048831f0b9e09e4090808c802b001c18f8007001215342c2852f04f2151c0058015078a024413e82730246048416c83a3002e0dc4042801f009a12aa00ac52f04f2094c1df83c504fa289c0488017063e048a008c63302d612a4325400b800e0c7c2c2858b077e0f14004852f0a9a001c13e827304f20b64381800b0b6a1bb437881fd048a06bc34f859304d2124c273841706e20052005c58b0b0a1c0c003832d062a0efc2a3854d001209e4008800b00fe0de43d9842080170ba41df83c505c214bc16c8253010a07c41bf83590f66106c014800b027618d4253400b80021124099806b001500462c58585000e00241748703065a0efc1e283ed0a5e151c2a68575042609f4139827905b204b4012807b00fe09141bc837502d204ec09280190cd204a401d811d00521a7c27f8010804b001c0968457062a002417483bf078a0b84297854d04f20b64129808503e20dfc1ac813b0892002e000859700160004099809f037a034a00cc093072e006426b402380f21ee200bc031038d004600b87f50582016c54585210eda1dbc63886e1065200d4595400b8936127c250897a8013001c19080091646008c005858909da002421b8cb9002206a4505402380161624299400b800a001c18f8007064200240038279046a002c591816c8017001c18f800a801b16142c586eb0212174a005c009078a001c13c8005046a153c1f240098012002c003832106010026003831f000e0c84005800909861c4400684f5000e001413c82d900461a3421980c9041601c408688c8804713d451784c3089600141398279079601dc2d780d11886046a006c00706420032009c4b301f50036004800705de002c002827d04e6) (q (ReplayFast.packedGroup 3 0x4003801b0102002400680270dee1e6401481cd067627cc402827904fa0c540178661185e024c22984e7000613b41bb8025043200aa001c235002e02ea000c0070036130c0408009001a009c0018021003a28bc65c83770a7600b400083f517fa09e413e8315005e001422980ba8003001c00d801d0a7600841b88377000632e404080d7001a009c0008279063e00bc229800e8003001c010837106ee006c00f808101ae003401380110002284413f80b10016071a008c01b100900360038015000e00340408011004e008c24b84071686124c26183ed0826132c018801909da196c13480130e9d00661e0808101ae) (ReplayFast.packedGroup 0 0x70792))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21398 : (runProg 6 (evenMask 217) (s21398,get4 s21398 0) p21398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h26 h44 h76 h86 h88 h90 h96 h100 h102 h104 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s21398 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4416 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z952,(R (R Z6688 u44 44) u108 108),Z952,Z952⟩,Z2156,(R Z3096 u44 44)⟩,⟨⟨(R u100 Z186 100),(R (R Z5028 u76 76) u102 102),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1129,Z6914,Z1129,Z1129⟩,Z2377,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z5427 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1490,(R (R Z7197 u44 44) u108 108),Z1490,Z1490⟩,(R u49 Z2597 49),Z3559⟩,⟨⟨Z703,Z5845,Z703,Z703⟩,⟨Z1871,(R Z7523 u88 88),Z1871,Z1871⟩,(R (R Z2885 u40 40) u54 54),Z3842⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4754 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z977,(R Z6750 u88 88),Z977,Z977⟩,(R Z2188 u108 108),(R u63 Z3140 63)⟩,⟨⟨(R Z268 u22 22),(R (R Z5112 u26 26) u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1192,Z6997,Z1192,Z1192⟩,(R u63 (R u15 Z2421 15) 63),Z3325⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5525 u26 26) u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z7235,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,(R Z2670 u36 36),Z3641⟩,⟨⟨(R u15 Z737 15),Z6036,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1933,(R Z7563 u88 88),Z1933,Z1933⟩,(R u113 Z2952 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4820 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,(R Z6796 u88 88),Z998,Z998⟩,Z2327,(R u118 Z3208 118)⟩,⟨⟨(R u15 Z320 15),Z5218,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1362,Z7040,Z1362,Z1362⟩,(R u49 Z2524 49),Z3434⟩,⟨⟨Z567,(R (R Z5562 u26 26) u90 90),Z567,Z567⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7286 u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2738 113),Z3704⟩,⟨⟨(R u15 Z763 15),Z6256,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z7723 u44 44) u108 108),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,Z2997,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4917 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1052 86),(R (R Z6874 u44 44) u108 108),(R u86 Z1052 86),(R u86 Z1052 86)⟩,Z2353,(R u127 Z3248 127)⟩,⟨⟨(R Z378 u40 40),(R Z5279 u102 102),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1394,Z7124,Z1394,Z1394⟩,(R u49 Z2543 49),Z3496⟩,⟨⟨(R u79 Z648 79),(R (R Z5583 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1788 u36 36),(R (R Z7389 u44 44) u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z2834 127),Z3767⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6512,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2128,(R (R Z7809 u44 44) u108 108),Z2128,Z2128⟩,(R u127 Z3045 127),Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4500,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z964,(R Z6717 u88 88),Z964,Z964⟩,Z2170,Z3112⟩,⟨⟨(R u1 Z201 1),Z5069,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1150,Z6929,Z1150,Z1150⟩,Z2384,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u65 Z450 65),Z5484,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1496 u95 95),(R Z7207 u88 88),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u113 Z2622 113),Z3578⟩,⟨⟨Z710,Z5853,Z710,Z710⟩,⟨Z1879,(R Z7528 u88 88),Z1879,Z1879⟩,(R u118 (R u104 Z2897 104) 118),Z3860⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4770 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z981,(R (R Z6759 u44 44) u108 108),Z981,Z981⟩,Z2229,(R u127 Z3154 127)⟩,⟨⟨(R Z273 u22 22),(R Z5160 u102 102),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1235,(R (R Z7011 u44 44) u108 108),Z1235,Z1235⟩,(R u127 (R u79 Z2447 79) 127),Z3359⟩,⟨⟨Z512,(R (R Z5529 u26 26) u90 90),Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7249,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u100 Z2683 100),Z3649⟩,⟨⟨(R u79 Z744 79),(R (R Z6084 u44 44) u108 108),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1950 u40 40) u54 54),(R (R Z7647 u44 44) u108 108),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,(R u113 Z2958 113),Z3992⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4824 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1010,(R Z6805 u88 88),Z1010,Z1010⟩,Z2339,(R u118 Z3217 118)⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5226 u26 26) u90 90) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,Z7049,Z1369,Z1369⟩,(R u113 Z2528 113),Z3452⟩,⟨⟨(R Z588 u44 44),(R (R Z5569 u26 26) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7310 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u118 (R u86 Z2788 86) 118),Z3733⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z6312,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z7736 u44 44) u108 108),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z3008,(R (R Z4134 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4952 u26 26) u76 76) u90 90),Z141,Z141⟩,⟨(R u86 Z1059 86),Z6884,(R u86 Z1059 86),(R u86 Z1059 86)⟩,Z2358,(R u127 Z3253 127)⟩,⟨⟨(R u104 Z392 104),Z5285,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u96 Z1425 96),(R (R Z7140 u44 44) u108 108),(R u96 Z1425 96),(R u96 Z1425 96)⟩,(R u49 Z2550 49),Z3508⟩,⟨⟨(R u79 Z659 79),Z5639,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1798 100),(R (R Z7448 u44 44) u108 108),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u127 Z2846 127),Z3793⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z6552 u44 44) u108 108),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2134,(R (R Z7843 u44 44) u108 108),Z2134,Z2134⟩,(R u127 Z3056 127),(R (R Z4376 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4624,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,Z6731,Z969,Z969⟩,Z2180,(R Z3121 u108 108)⟩,⟨⟨(R u65 Z232 65),(R (R Z5102 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1174,(R Z6951 u88 88),Z1174,Z1174⟩,(R Z2396 u102 102),(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨Z460,(R (R Z5514 u26 26) u90 90),Z460,Z460⟩,⟨Z1510,(R Z7214 u88 88),Z1510,Z1510⟩,(R u113 Z2633 113),Z3596⟩,⟨⟨Z719,Z5964,Z719,Z719⟩,⟨Z1917,(R Z7542 u88 88),Z1917,Z1917⟩,(R u49 Z2920 49),Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4781,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z985,(R Z6765 u88 88),Z985,Z985⟩,(R Z2238 u108 108),(R u127 Z3165 127)⟩,⟨⟨(R u86 Z287 86),Z5174,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1273,Z7026,Z1273,Z1273⟩,(R Z2477 u44 44),Z3395⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5552 u26 26) u90 90) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u96 Z1651 96),Z7266,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u100 Z2693 100),Z3672⟩,⟨⟨(R u79 Z750 79),Z6192,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2004 104),Z7694,(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z2976,Z4020⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4872 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1018 u88 88),(R (R Z6824 u44 44) u108 108),(R Z1018 u88 88),(R Z1018 u88 88)⟩,Z2344,Z3222⟩,⟨⟨(R u79 Z344 79),(R (R Z5230 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1376,(R (R Z7077 u44 44) u108 108),Z1376,Z1376⟩,(R u113 Z2532 113),Z3462⟩,⟨⟨(R u15 Z620 15),(R (R Z5574 u26 26) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1734 u36 36),Z7333,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u118 (R u86 Z2797 86) 118),Z3758⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z6364 u88 88),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2110,Z7756,Z2110,Z2110⟩,(R Z3015 u90 90),(R (R Z4200 u26 26) u90 90)⟩⟩,⟨⟨⟨Z155,(R (R (R Z4971 u26 26) u76 76) u90 90),Z155,Z155⟩,⟨(R u86 Z1110 86),Z6901,(R u86 Z1110 86),(R u86 Z1110 86)⟩,Z2362,(R u127 Z3258 127)⟩,⟨⟨Z406,Z5308,Z406,Z406⟩,⟨Z1447,(R (R Z7164 u44 44) u108 108),Z1447,Z1447⟩,(R u113 Z2571 113),Z3521⟩,⟨⟨Z679,(R Z5801 u102 102),Z679,Z679⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z7482 u44 44) u108 108),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u127 Z2852 127),Z3823⟩,⟨⟨Z917,Z6588,Z917,Z917⟩,Z2142,(R u127 Z3063 127),(R (R Z4400 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4696,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,(R (R Z6743 u44 44) u108 108),Z973,Z973⟩,(R Z2184 u108 108),(R u63 Z3125 63)⟩,⟨⟨Z244,(R (R Z5108 u26 26) u90 90),Z244,Z244⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z6958 u88 88),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,Z2401,Z3319⟩,⟨⟨Z492,(R (R Z5519 u26 26) u90 90),Z492,Z492⟩,⟨(R u96 Z1530 96),Z7223,(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2645,Z3632⟩,⟨⟨Z723,Z5992,Z723,Z723⟩,⟨(R Z1922 u102 102),(R (R (R Z7557 u44 44) u88 88) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u113 Z2940 113),Z3876⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4814 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,Z6776,Z989,Z989⟩,Z2300,(R Z3198 u54 54)⟩,⟨⟨(R u15 Z302 15),Z5186,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1285 u90 90),Z7031,(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u104 Z2495 104),Z3417⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5556 u26 26) u90 90) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z7271,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,(R u118 (R u113 Z2727 113) 118),Z3686⟩,⟨⟨Z758,(R (R Z6216 u44 44) u108 108),Z758,Z758⟩,⟨(R u104 Z2010 104),(R (R Z7707 u44 44) u108 108),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R Z2989 u26 26),(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4898,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1023,Z6835,Z1023,Z1023⟩,Z2349,(R u63 Z3237 63)⟩,⟨⟨Z359,(R (R Z5234 u26 26) u90 90),Z359,Z359⟩,⟨(R Z1389 u95 95),(R (R (R Z7090 u44 44) u88 88) u108 108),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u113 Z2537 113),Z3489⟩,⟨⟨Z643,(R (R Z5579 u26 26) u90 90),Z643,Z643⟩,⟨(R u100 Z1753 100),Z7349,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u63 Z2811 63),Z3762⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6428,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2116,Z7763,Z2116,Z2116⟩,(R u63 Z3024 63),Z4320⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u118 (R u86 Z1120 86) 118),Z6909,(R u118 (R u86 Z1120 86) 118),(R u118 (R u86 Z1120 86) 118)⟩,Z2366,(R u63 Z3265 63)⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5422 u26 26) u90 90) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1471,Z7178,Z1471,Z1471⟩,(R u113 Z2575 113),Z3547⟩,⟨⟨Z691,(R Z5810 u102 102),Z691,Z691⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z7509 u88 88),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R (R Z2880 u40 40) u54 54),Z3829⟩,⟨⟨Z948,Z6628,Z948,Z948⟩,Z2146,Z3086,(R (R Z4412 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4418 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z960,Z6713,Z960,Z960⟩,Z2167,Z3101⟩,⟨⟨(R Z188 u76 76),Z5058,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1130,Z6916,Z1130,Z1130⟩,Z2378,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z5428 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1491,(R Z7202 u88 88),Z1491,Z1491⟩,(R u49 Z2598 49),Z3560⟩,⟨⟨Z704,Z5848,Z704,Z704⟩,⟨Z1873,(R Z7525 u88 88),Z1873,Z1873⟩,(R u118 Z2886 118),Z3847⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4759 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z978,Z6751,Z978,Z978⟩,Z2189,(R u127 Z3151 127)⟩,⟨⟨Z269,(R (R Z5113 u26 26) u90 90),Z269,Z269⟩,⟨Z1201,Z6998,Z1201,Z1201⟩,(R u127 (R u79 Z2437 79) 127),Z3351⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5526 u26 26) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u96 Z1542 96),Z7238,(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R Z2671 u36 36),Z3642⟩,⟨⟨(R u15 Z741 15),Z6052,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1942,Z7584,Z1942,Z1942⟩,(R u113 Z2953 113),Z3882⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4821 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,(R (R (R Z6801 u44 44) u88 88) u108 108),Z999,Z999⟩,Z2328,(R u118 Z3211 118)⟩,⟨⟨(R u79 Z328 79),Z5221,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1363,Z7042,Z1363,Z1363⟩,(R u113 Z2525 113),Z3437⟩,⟨⟨Z579,(R (R Z5564 u26 26) u90 90),Z579,Z579⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7289,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2743 113),Z3706⟩,⟨⟨(R u15 Z765 15),Z6264,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2065 104),(R (R Z7724 u44 44) u108 108),(R u104 Z2065 104),(R u104 Z2065 104)⟩,Z3002,Z4124⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4920 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1053 86),(R (R Z6875 u44 44) u108 108),(R u86 Z1053 86),(R u86 Z1053 86)⟩,Z2355,(R u127 Z3249 127)⟩,⟨⟨(R Z379 u40 40),(R Z5281 u102 102),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1403,(R (R Z7132 u44 44) u108 108),Z1403,Z1403⟩,(R u49 Z2544 49),Z3498⟩,⟨⟨(R u79 Z656 79),(R (R Z5584 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1789 u36 36),(R Z7401 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z2837 127),Z3769⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z6536,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2130,(R (R Z7811 u44 44) u108 108),Z2130,Z2130⟩,(R u127 Z3049 127),Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4512,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z965,Z6720,Z965,Z965⟩,Z2171,Z3115⟩,⟨⟨(R u1 Z212 1),Z5070,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1154,(R (R Z6941 u44 44) u108 108),Z1154,Z1154⟩,Z2386,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5509 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1497 u95 95),(R (R (R Z7210 u44 44) u88 88) u108 108),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u113 Z2623 113),Z3579⟩,⟨⟨Z715,Z5870,Z715,Z715⟩,⟨Z1880,(R Z7530 u88 88),Z1880,Z1880⟩,(R u118 (R u104 Z2899 104) 118),Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4772,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,Z6760,Z982,Z982⟩,Z2230,(R u127 Z3162 127)⟩,⟨⟨(R u86 Z276 86),(R Z5161 u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1247,Z7012,Z1247,Z1247⟩,Z2454,Z3380⟩,⟨⟨(R u15 Z513 15),(R (R Z5530 u26 26) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7252 u44 44) u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u100 Z2687 100),Z3661⟩,⟨⟨(R u79 Z746 79),(R (R Z6152 u44 44) u108 108),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1977,Z7649,Z1977,Z1977⟩,Z2961,(R (R Z3994 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4825 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1011,Z6807,Z1011,Z1011⟩,Z2340,(R u118 Z3218 118)⟩,⟨⟨(R u79 Z340 79),(R (R Z5227 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1370,Z7050,Z1370,Z1370⟩,(R u113 Z2529 113),Z3456⟩,⟨⟨(R Z590 u44 44),(R (R Z5570 u26 26) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7312 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u118 Z2790 118),Z3735⟩,⟨⟨(R u79 Z788 79),Z6320,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z7743 u44 44) u108 108),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,Z3012,(R (R Z4135 u26 26) u90 90)⟩⟩,⟨⟨⟨Z146,(R (R (R Z4966 u26 26) u76 76) u90 90),Z146,Z146⟩,⟨Z1075,(R Z6887 u88 88),Z1075,Z1075⟩,Z2359,(R u127 Z3254 127)⟩,⟨⟨(R u104 Z394 104),Z5295,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u96 Z1427 96),(R (R Z7147 u44 44) u108 108),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u49 Z2551 49),Z3509⟩,⟨⟨(R u79 Z660 79),Z5640,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1799 100),Z7450,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u127 Z2847 127),Z3794⟩,⟨⟨(R u86 Z902 86),Z6568,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z2135,(R (R Z7845 u44 44) u108 108),Z2135,Z2135⟩,(R u127 Z3057 127),(R (R (R Z4388 u26 26) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4636,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,Z6732,Z970,Z970⟩,Z2181,(R Z3122 u108 108)⟩,⟨⟨(R u65 Z233 65),(R (R Z5103 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R (R Z6954 u44 44) u88 88) u108 108),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R Z2398 u102 102),(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨Z463,(R (R Z5516 u26 26) u90 90),Z463,Z463⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),Z7216,(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,(R u113 Z2634 113),Z3602⟩,⟨⟨Z720,Z5972,Z720,Z720⟩,⟨(R Z1918 u102 102),(R Z7543 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u49 Z2921 49),Z3873⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4783,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z986,Z6767,Z986,Z986⟩,(R Z2240 u108 108),(R u127 Z3166 127)⟩,⟨⟨(R u86 Z290 86),Z5176,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1280,(R (R Z7027 u44 44) u108 108),Z1280,Z1280⟩,(R Z2478 u40 40),Z3397⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5553 u26 26) u90 90) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R Z7267 u44 44) u108 108),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,Z2695,Z3680⟩,⟨⟨(R u79 Z751 79),Z6196,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2006 104),Z7696,(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z2977,Z4028⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4875 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1019 u88 88),Z6826,(R Z1019 u88 88),(R Z1019 u88 88)⟩,Z2345,(R u118 Z3223 118)⟩,⟨⟨(R u79 Z346 79),(R (R Z5231 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1377,(R Z7084 u88 88),Z1377,Z1377⟩,(R u113 Z2534 113),Z3463⟩,⟨⟨(R u15 Z621 15),(R (R Z5575 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1735 u36 36),(R (R Z7338 u44 44) u108 108),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u118 (R Z2800 u102 102) 118),Z3759⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6380 u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2112,(R (R Z7759 u44 44) u108 108),Z2112,Z2112⟩,(R Z3016 u90 90),(R (R Z4313 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,(R (R (R Z4972 u26 26) u76 76) u90 90),Z158,Z158⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z6903 u88 88),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,Z2363,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z414 1),Z5311,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,(R (R Z7166 u44 44) u108 108),Z1452,Z1452⟩,(R u118 (R u113 Z2572 113) 118),Z3525⟩,⟨⟨Z688,(R Z5802 u102 102),Z688,Z688⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z7491 u88 88),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,Z2855,Z3826⟩,⟨⟨Z922,Z6608,Z922,Z922⟩,Z2143,Z3068,(R (R Z4406 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4720,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z974,Z6744,Z974,Z974⟩,(R Z2185 u108 108),(R u63 Z3126 63)⟩,⟨⟨Z247,(R (R Z5109 u26 26) u90 90),Z247,Z247⟩,⟨(R Z1181 u95 95),(R (R Z6987 u44 44) u108 108),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R u63 (R u15 Z2411 15) 63),Z3320⟩,⟨⟨Z503,(R (R Z5520 u26 26) u90 90),Z503,Z503⟩,⟨(R u86 Z1534 86),Z7226,(R u86 Z1534 86),(R u86 Z1534 86)⟩,Z2647,Z3633⟩,⟨⟨(R u15 Z731 15),Z6008,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1923,(R (R (R Z7558 u44 44) u88 88) u108 108),Z1923,Z1923⟩,(R u113 Z2943 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4817 u26 26) u90 90) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z990,(R (R Z6788 u44 44) u108 108),Z990,Z990⟩,Z2318,Z3200⟩,⟨⟨(R u15 Z305 15),(R (R Z5208 u26 26) u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1286 u90 90),Z7033,(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R Z2503 u108 108),Z3418⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5557 u26 26) u90 90) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R (R Z7278 u44 44) u108 108),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,(R u118 (R u113 Z2731 113) 118),Z3697⟩,⟨⟨(R u15 Z759 15),Z6220,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2029,Z7711,Z2029,Z2029⟩,(R Z2990 u26 26),(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4900,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1046 u22 22),(R (R Z6843 u44 44) u108 108),(R Z1046 u22 22),(R Z1046 u22 22)⟩,Z2350,(R u63 Z3238 63)⟩,⟨⟨Z365,(R Z5238 u102 102),Z365,Z365⟩,⟨(R Z1390 u95 95),(R Z7091 u88 88),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u113 Z2538 113),Z3491⟩,⟨⟨(R u79 Z645 79),(R (R Z5580 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1763 u102 102),(R (R Z7357 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u63 Z2814 63),Z3763⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z6432 u44 44) u108 108),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2119,Z7767,Z2119,Z2119⟩,(R u63 Z3025 63),(R Z4336 u102 102)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u118 (R u86 Z1121 86) 118),Z6911,(R u118 (R u86 Z1121 86) 118),(R u118 (R u86 Z1121 86) 118)⟩,Z2367,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z5424 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1473,(R (R Z7183 u44 44) u108 108),Z1473,Z1473⟩,(R u113 Z2576 113),Z3550⟩,⟨⟨Z693,Z5824,Z693,Z693⟩,⟨(R u100 Z1860 100),(R Z7512 u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R (R Z2882 u40 40) u54 54),Z3830⟩,⟨⟨Z949,(R (R Z6656 u44 44) u108 108),Z949,Z949⟩,Z2153,Z3089,(R (R Z4413 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4420 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z961,Z6714,Z961,Z961⟩,Z2168,Z3106⟩,⟨⟨Z194,(R (R Z5059 u26 26) u90 90),Z194,Z194⟩,⟨Z1135,(R Z6918 u88 88),Z1135,Z1135⟩,Z2380,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5429 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1494 u95 95),(R Z7203 u88 88),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u49 Z2610 49),Z3572⟩,⟨⟨Z706,Z5849,Z706,Z706⟩,⟨Z1874,(R (R (R Z7526 u44 44) u88 88) u108 108),Z1874,Z1874⟩,(R u118 (R u104 Z2888 104) 118),Z3848⟩⟩,⟨⟨⟨Z35,Z4764,Z35,Z35⟩,⟨Z979,Z6752,Z979,Z979⟩,(R Z2212 u44 44),(R u127 Z3152 127)⟩,⟨⟨(R Z270 u22 22),(R (R Z5114 u26 26) u90 90),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1204 u22 22) u32 32),Z7000,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,(R u127 (R u79 Z2443 79) 127),Z3352⟩,⟨⟨(R Z510 u90 90),(R (R Z5527 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u86 Z1546 86),(R (R Z7243 u44 44) u108 108),(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u100 Z2679 100),Z3644⟩,⟨⟨(R u79 Z742 79),Z6064,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1945 u40 40) u54 54),(R (R Z7592 u44 44) u108 108),(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,(R u113 Z2955 113),Z3883⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4822 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1004,(R Z6802 u88 88),Z1004,Z1004⟩,Z2331,(R u118 Z3212 118)⟩,⟨⟨(R u79 Z331 79),(R (R Z5222 u26 26) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,Z7047,Z1364,Z1364⟩,(R u113 Z2526 113),Z3449⟩,⟨⟨Z586,(R (R Z5565 u26 26) u90 90),Z586,Z586⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7291,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2745 113),Z3716⟩,⟨⟨(R u15 Z767 15),(R (R Z6276 u44 44) u108 108),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z7726 u44 44) u108 108),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,Z3003,Z4132⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1057 86),(R (R Z6877 u44 44) u108 108),(R u86 Z1057 86),(R u86 Z1057 86)⟩,Z2356,(R u127 Z3250 127)⟩,⟨⟨(R u104 Z383 104),(R Z5283 u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1404,Z7134,Z1404,Z1404⟩,(R u49 Z2545 49),Z3500⟩,⟨⟨(R u79 Z657 79),(R (R Z5585 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1796 100),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u127 Z2840 127),Z3773⟩,⟨⟨(R Z887 u22 22),Z6540,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2131,(R (R Z7833 u44 44) u108 108),Z2131,Z2131⟩,(R u127 Z3050 127),(R (R Z4372 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4604 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z966,(R (R Z6726 u44 44) u108 108),Z966,Z966⟩,Z2172,(R Z3118 u108 108)⟩,⟨⟨(R u1 Z213 1),Z5072,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1155,(R Z6948 u88 88),Z1155,Z1155⟩,Z2390,(R u127 Z3296 127)⟩,⟨⟨Z455,(R (R (R Z5512 u26 26) u90 90) u102 102),Z455,Z455⟩,⟨(R Z1499 u95 95),(R Z7211 u88 88),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2624 113),Z3589⟩,⟨⟨Z716,Z5872,Z716,Z716⟩,⟨Z1881,(R (R (R Z7534 u44 44) u88 88) u108 108),Z1881,Z1881⟩,Z2912,Z3863⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4777,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z983,Z6761,Z983,Z983⟩,(R Z2236 u108 108),(R u127 Z3163 127)⟩,⟨⟨(R u86 Z281 86),(R Z5164 u102 102),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1259 u26 26),Z7015,(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R (R Z2475 u40 40) u44 44),Z3392⟩,⟨⟨(R u15 Z517 15),(R (R Z5531 u26 26) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u96 Z1644 96),Z7253,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u100 Z2690 100),Z3666⟩,⟨⟨(R u79 Z747 79),(R Z6180 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2001 u40 40),(R (R Z7679 u44 44) u108 108),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2965,(R (R Z3996 u26 26) u90 90)⟩⟩,⟨⟨⟨Z87,Z4834,Z87,Z87⟩,⟨Z1016,Z6817,Z1016,Z1016⟩,Z2342,(R u118 Z3220 118)⟩,⟨⟨(R u79 Z341 79),(R (R Z5228 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1371,Z7052,Z1371,Z1371⟩,(R u113 Z2530 113),Z3458⟩,⟨⟨(R Z591 u44 44),(R (R Z5571 u26 26) u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1712,(R (R (R Z7315 u44 44) u88 88) u108 108),Z1712,Z1712⟩,(R u118 (R u86 Z2792 86) 118),Z3739⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z6328,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2083,Z7745,Z2083,Z2083⟩,(R Z3013 u90 90),(R (R Z4136 u26 26) u90 90)⟩⟩,⟨⟨⟨Z152,(R (R (R Z4967 u26 26) u76 76) u90 90),Z152,Z152⟩,⟨(R u86 Z1107 86),Z6891,(R u86 Z1107 86),(R u86 Z1107 86)⟩,Z2360,(R u127 Z3255 127)⟩,⟨⟨(R u104 Z397 104),Z5297,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u96 Z1438 96),(R (R Z7158 u44 44) u108 108),(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R u118 (R u113 Z2568 113) 118),Z3510⟩,⟨⟨Z669,(R Z5797 u102 102),Z669,Z669⟩,⟨(R u100 Z1800 100),Z7464,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u127 Z2849 127),Z3799⟩,⟨⟨(R u86 Z903 86),Z6572,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2136,(R (R Z7847 u44 44) u108 108),Z2136,Z2136⟩,(R u127 Z3061 127),(R (R Z4392 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4648,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,(R Z6734 u88 88),Z971,Z971⟩,Z2182,(R Z3123 u108 108)⟩,⟨⟨(R u65 Z238 65),(R (R (R Z5106 u26 26) u90 90) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z6955 u88 88),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R Z2399 u102 102),Z3317⟩,⟨⟨Z472,(R (R Z5517 u26 26) u90 90),Z472,Z472⟩,⟨(R u96 (R u86 Z1528 86) 96),Z7219,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,(R u113 Z2635 113),Z3613⟩,⟨⟨Z721,(R Z5976 u88 88),Z721,Z721⟩,⟨(R Z1919 u102 102),(R Z7545 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u49 Z2929 49),Z3874⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4799 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z987,Z6768,Z987,Z987⟩,Z2241,Z3175⟩,⟨⟨(R Z295 u102 102),Z5177,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1282 u90 90),(R (R Z7028 u44 44) u108 108),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R (R Z2479 u40 40) u44 44),Z3399⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5554 u26 26) u90 90) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z7268,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,(R u49 Z2717 49),Z3682⟩,⟨⟨(R u79 Z755 79),Z6204,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2007 104),(R (R Z7700 u44 44) u108 108),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z2982,Z4036⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4894,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1021 u88 88),Z6829,(R Z1021 u88 88),(R Z1021 u88 88)⟩,Z2347,Z3226⟩,⟨⟨Z349,(R (R Z5232 u26 26) u90 90),Z349,Z349⟩,⟨Z1382,(R Z7085 u88 88),Z1382,Z1382⟩,(R u113 Z2535 113),Z3465⟩,⟨⟨(R u15 Z622 15),(R (R Z5576 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1736 u36 36),Z7340,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2806,Z3760⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2113,(R (R Z7760 u44 44) u108 108),Z2113,Z2113⟩,(R Z3017 u90 90),(R (R Z4314 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4973 u26 26) u76 76) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z6904,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,Z2364,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5418 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1453,(R Z7174 u88 88),Z1453,Z1453⟩,(R u118 (R u113 Z2573 113) 118),Z3536⟩,⟨⟨Z689,(R Z5807 u102 102),Z689,Z689⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,Z2859,Z3827⟩,⟨⟨Z940,(R (R Z6612 u44 44) u108 108),Z940,Z940⟩,Z2144,Z3071,(R (R Z4408 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z975,Z6747,Z975,Z975⟩,(R Z2186 u108 108),(R u63 Z3127 63)⟩,⟨⟨Z260,(R (R Z5110 u26 26) u90 90),Z260,Z260⟩,⟨Z1188,Z6988,Z1188,Z1188⟩,(R u63 (R u15 Z2417 15) 63),Z3323⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z5523 u26 26) u90 90) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1536,Z7228,Z1536,Z1536⟩,Z2665,Z3637⟩,⟨⟨(R u15 Z732 15),(R (R Z6012 u44 44) u108 108),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1929,(R (R (R Z7560 u44 44) u88 88) u108 108),Z1929,Z1929⟩,(R u113 Z2946 113),Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4818 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z991,(R Z6793 u88 88),Z991,Z991⟩,Z2319,(R Z3201 u54 54)⟩,⟨⟨(R u15 Z308 15),Z5210,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,Z7037,Z1341,Z1341⟩,(R u49 Z2511 49),Z3420⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5558 u26 26) u90 90) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7283 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u118 (R u113 Z2732 113) 118),Z3699⟩,⟨⟨(R u15 Z760 15),Z6232,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z7718 u44 44) u108 108),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,Z2992,(R (R (R Z4068 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),Z6844,(R Z1048 u22 22),(R Z1048 u22 22)⟩,Z2351,(R u63 Z3241 63)⟩,⟨⟨(R Z375 u40 40),(R Z5249 u102 102),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1392 u95 95),(R Z7094 u88 88),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u113 Z2540 113),Z3493⟩,⟨⟨(R u79 Z646 79),(R (R Z5581 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,Z7359,Z1765,Z1765⟩,(R u63 Z2815 63),Z3764⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6476 u44 44) u108 108),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2121,(R (R Z7787 u44 44) u108 108),Z2121,Z2121⟩,(R u63 Z3036 63),Z4340⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R (R Z6912 u44 44) u108 108),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,Z2368,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z437 65),(R (R Z5425 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1478,Z7184,Z1478,Z1478⟩,(R u113 Z2577 113),Z3553⟩,⟨⟨Z694,Z5828,Z694,Z694⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R (R Z7517 u44 44) u88 88) u108 108),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R (R Z2883 u40 40) u54 54),Z3831⟩,⟨⟨Z950,(R (R Z6676 u44 44) u108 108),Z950,Z950⟩,Z2154,(R Z3092 u44 44),(R (R Z4414 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4496,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z963,Z6715,Z963,Z963⟩,Z2169,Z3110⟩,⟨⟨(R u1 Z200 1),(R Z5064 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1142,(R (R Z6927 u44 44) u108 108),Z1142,Z1142⟩,Z2381,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5430 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1495 u95 95),(R Z7205 u88 88),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u113 Z2621 113),Z3575⟩,⟨⟨Z707,Z5852,Z707,Z707⟩,⟨Z1875,(R Z7527 u88 88),Z1875,Z1875⟩,(R u118 Z2896 118),Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4767,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,Z6758,Z980,Z980⟩,(R Z2214 u44 44),(R u127 Z3153 127)⟩,⟨⟨(R Z272 u22 22),(R Z5158 u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z7004 u44 44) u108 108),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,(R u127 (R u79 Z2446 79) 127),Z3357⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5528 u26 26) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7247,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u100 Z2681 100),Z3647⟩,⟨⟨(R u79 Z743 79),Z6080,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1948 u40 40) u54 54),(R (R Z7623 u44 44) u108 108),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,(R u113 Z2956 113),Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4823 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1005,(R Z6803 u88 88),Z1005,Z1005⟩,Z2338,(R u118 Z3214 118)⟩,⟨⟨(R u79 Z334 79),(R (R Z5223 u26 26) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1366,(R (R Z7048 u44 44) u108 108),Z1366,Z1366⟩,(R u113 Z2527 113),Z3451⟩,⟨⟨(R Z587 u44 44),(R (R Z5568 u26 26) u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7308 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u118 (R u86 Z2783 86) 118),Z3719⟩,⟨⟨(R u79 Z786 79),Z6280,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z7729,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z3005,(R (R Z4133 u26 26) u90 90)⟩⟩,⟨⟨⟨Z139,(R (R Z4928 u76 76) u102 102),Z139,Z139⟩,⟨(R u86 Z1058 86),Z6880,(R u86 Z1058 86),(R u86 Z1058 86)⟩,Z2357,(R u127 Z3251 127)⟩,⟨⟨(R u104 Z386 104),(R Z5284 u102 102),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1414,Z7136,Z1414,Z1414⟩,(R u49 Z2549 49),Z3505⟩,⟨⟨(R u79 Z658 79),(R (R Z5586 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1797 100),(R (R Z7439 u44 44) u108 108),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u127 Z2841 127),Z3774⟩,⟨⟨(R Z888 u26 26),Z6548,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2133,(R (R Z7836 u44 44) u108 108),Z2133,Z2133⟩,(R u127 Z3051 127),(R (R Z4374 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4608 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z967,Z6727,Z967,Z967⟩,Z2179,(R Z3120 u108 108)⟩,⟨⟨(R u65 Z227 65),(R (R Z5088 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1168,(R Z6949 u88 88),Z1168,Z1168⟩,(R Z2395 u102 102),(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨Z459,(R (R Z5513 u26 26) u90 90),Z459,Z459⟩,⟨Z1500,(R Z7212 u88 88),Z1500,Z1500⟩,(R u113 Z2632 113),Z3595⟩,⟨⟨Z718,(R (R Z5934 u44 44) u108 108),Z718,Z718⟩,⟨Z1896,(R (R (R Z7541 u44 44) u88 88) u108 108),Z1896,Z1896⟩,(R u49 Z2914 49),Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4780,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z984,Z6763,Z984,Z984⟩,(R Z2237 u108 108),(R u127 Z3164 127)⟩,⟨⟨(R u86 Z285 86),Z5173,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1260 u26 26),(R (R Z7022 u44 44) u108 108),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R (R Z2476 u40 40) u44 44),Z3393⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5551 u26 26) u90 90) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 Z1645 96),Z7254,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u100 Z2692 100),Z3670⟩,⟨⟨(R u79 Z748 79),Z6184,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2002 u40 40),(R (R Z7692 u44 44) u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z2971,(R Z4016 u102 102)⟩⟩,⟨⟨⟨Z88,(R Z4871 u102 102),Z88,Z88⟩,⟨(R Z1017 u88 88),Z6819,(R Z1017 u88 88),(R Z1017 u88 88)⟩,Z2343,(R u118 Z3221 118)⟩,⟨⟨(R u79 Z343 79),(R (R Z5229 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1375,(R (R Z7063 u44 44) u108 108),Z1375,Z1375⟩,(R u113 Z2531 113),Z3460⟩,⟨⟨Z618,(R (R Z5573 u26 26) u90 90),Z618,Z618⟩,⟨(R Z1733 u36 36),(R Z7317 u88 88),(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R u118 (R u86 Z2794 86) 118),Z3756⟩,⟨⟨(R u79 Z793 79),(R (R Z6332 u44 44) u108 108),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2108,(R (R Z7754 u44 44) u108 108),Z2108,Z2108⟩,(R Z3014 u90 90),(R (R Z4198 u26 26) u90 90)⟩⟩,⟨⟨⟨Z153,(R (R (R (R Z4970 u26 26) u76 76) u90 90) u102 102),Z153,Z153⟩,⟨(R u118 (R u86 Z1109 86) 118),(R (R Z6896 u44 44) u108 108),(R u118 (R u86 Z1109 86) 118),(R u118 (R u86 Z1109 86) 118)⟩,Z2361,(R u127 Z3257 127)⟩,⟨⟨(R Z400 u88 88),Z5307,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z7163 u44 44) u108 108),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,(R u113 Z2569 113),Z3517⟩,⟨⟨Z671,(R Z5798 u102 102),Z671,Z671⟩,⟨Z1817,(R (R Z7479 u44 44) u108 108),Z1817,Z1817⟩,(R u127 Z2850 127),Z3800⟩,⟨⟨(R Z914 u90 90),(R (R Z6584 u44 44) u108 108),(R Z914 u90 90),(R Z914 u90 90)⟩,Z2141,(R u127 Z3062 127),(R (R Z4396 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,Z6737,Z972,Z972⟩,(R Z2183 u108 108),Z3124⟩,⟨⟨(R u65 Z239 65),(R (R Z5107 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z6956 u88 88),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,(R Z2400 u102 102),Z3318⟩,⟨⟨(R Z484 u26 26),(R (R Z5518 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u96 Z1529 96),(R (R Z7222 u44 44) u108 108),(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R u113 Z2636 113),Z3620⟩,⟨⟨Z722,Z5980,Z722,Z722⟩,⟨(R Z1920 u102 102),(R (R (R Z7552 u44 44) u88 88) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u49 Z2932 49),Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4813 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z988,(R (R Z6774 u44 44) u108 108),Z988,Z988⟩,Z2295,Z3177⟩,⟨⟨Z300,Z5183,Z300,Z300⟩,⟨(R Z1283 u90 90),(R (R Z7030 u44 44) u108 108),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u104 Z2494 104),Z3412⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5555 u26 26) u90 90) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z7269,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,(R u49 Z2719 49),Z3684⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z6212,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u104 Z2009 104),Z7701,(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z2986,Z4044⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4897,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1022 u88 88),(R (R Z6834 u44 44) u108 108),(R Z1022 u88 88),(R Z1022 u88 88)⟩,Z2348,(R u63 Z3234 63)⟩,⟨⟨Z353,(R (R Z5233 u26 26) u90 90),Z353,Z353⟩,⟨(R Z1388 u95 95),(R Z7087 u88 88),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u113 Z2536 113),Z3488⟩,⟨⟨(R u15 Z634 15),(R (R Z5577 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1737,(R (R Z7348 u44 44) u108 108),Z1737,Z1737⟩,(R u63 Z2808 63),Z3761⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6412,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2115,(R (R Z7762 u44 44) u108 108),Z2115,Z2115⟩,Z3018,(R (R Z4315 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z4975 u26 26) u76 76) u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u86 Z1119 86),Z6907,(R u86 Z1119 86),(R u86 Z1119 86)⟩,Z2365,Z3264⟩,⟨⟨(R u1 Z423 1),(R (R Z5419 u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1470,Z7176,Z1470,Z1470⟩,(R u118 (R u113 Z2574 113) 118),Z3545⟩,⟨⟨Z690,(R Z5809 u102 102),Z690,Z690⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,Z2866,Z3828⟩,⟨⟨Z941,Z6616,Z941,Z941⟩,Z2145,Z3082,(R (R Z4410 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4751,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,Z6748,Z976,Z976⟩,Z2187,(R u63 Z3128 63)⟩,⟨⟨Z262,(R (R Z5111 u26 26) u90 90),Z262,Z262⟩,⟨Z1189,(R (R Z6996 u44 44) u108 108),Z1189,Z1189⟩,(R u63 (R u15 Z2420 15) 63),Z3324⟩,⟨⟨(R Z507 u76 76),(R (R Z5524 u26 26) u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u96 (R u86 Z1540 86) 96),(R (R Z7233 u44 44) u108 108),(R u96 (R u86 Z1540 86) 96),(R u96 (R u86 Z1540 86) 96)⟩,(R Z2668 u36 36),Z3639⟩,⟨⟨(R u15 Z735 15),Z6028,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1931,(R Z7561 u88 88),Z1931,Z1931⟩,(R u113 Z2947 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4819 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z994,(R Z6794 u88 88),Z994,Z994⟩,Z2326,(R Z3203 u54 54)⟩,⟨⟨(R u15 Z309 15),Z5215,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1343,(R Z7039 u88 88),Z1343,Z1343⟩,(R u49 Z2522 49),Z3433⟩,⟨⟨(R Z562 u76 76),(R (R Z5561 u26 26) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7284 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u118 (R u113 Z2733 113) 118),Z3703⟩,⟨⟨(R u15 Z762 15),(R Z6240 u88 88),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z7722,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,Z2994,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4912 u76 76) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1051 86),Z6847,(R u86 Z1051 86),(R u86 Z1051 86)⟩,Z2352,(R u63 Z3247 63)⟩,⟨⟨(R Z377 u40 40),Z5255,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R Z1393 u95 95),(R (R Z7123 u44 44) u108 108),(R Z1393 u95 95),(R Z1393 u95 95)⟩,Z2541,Z3495⟩,⟨⟨(R u79 Z647 79),(R (R Z5582 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1783,(R (R Z7388 u44 44) u108 108),Z1783,Z1783⟩,(R u63 Z2826 63),Z3765⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6496,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2125,(R (R Z7808 u44 44) u108 108),Z2125,Z2125⟩,(R u63 Z3037 63),Z4344⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z5024 u76 76) u102 102),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R u86 Z1123 86) u88 88),Z6913,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,Z2375,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z440 65),(R (R Z5426 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1480,Z7185,Z1480,Z1480⟩,Z2594,Z3557⟩,⟨⟨Z695,Z5843,Z695,Z695⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z7518 u88 88),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R Z2884 u40 40),Z3832⟩,⟨⟨Z951,(R (R Z6680 u44 44) u108 108),Z951,Z951⟩,Z2155,(R Z3094 u44 44),(R (R Z4415 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21398 ok21398)
