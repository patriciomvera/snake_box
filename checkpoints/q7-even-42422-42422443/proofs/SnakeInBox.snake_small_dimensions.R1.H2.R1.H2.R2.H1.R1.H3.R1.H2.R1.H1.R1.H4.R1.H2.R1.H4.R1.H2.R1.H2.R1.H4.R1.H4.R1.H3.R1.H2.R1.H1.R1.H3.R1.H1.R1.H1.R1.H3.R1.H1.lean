import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s24932 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 138548935098396) (lf 155659) (lf 155659)) (node (lf 57727112241161) (lf 891820484734795844) (lf 57727112241161) (lf 57727112241161)) (node (lf 134705007206597) (lf 1044938474622779440) (lf 134705007206597) (lf 134705007206597)) (lf 16577781975)) (node (node (lf 13624270987) (lf 138552693194836) (lf 13624270987) (lf 13624270987)) (node (lf 133053390676114) (lf 747672308155727880) (lf 133053390676114) (lf 133053390676114)) (node (lf 1826911) (lf 9003074060844199149628) (lf 1826911) (lf 1826911)) (lf 139104664527069)) (node (node (lf 7748434236364146507923) (lf 1044957718224109576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1024061) (lf 7231889365801174908940) (lf 1024061) (lf 1024061)) (lf 9076870068535266164902) (lf 3375389)) (node (node (lf 6936696433977169445004) (lf 1004403883382341674) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8781650092016033906830) (lf 8560181044298291658772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129722695761) (lf 3228003))) (node (node (node (lf 9463472261) (lf 123156577386536) (lf 9463472261) (lf 9463472261)) (node (lf 3959808043) (lf 1099000917779185732) (lf 3959808043) (lf 3959808043)) (node (lf 9076798001593970114710) (lf 945870276460675120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712130745)) (node (node (lf 1171471) (lf 119861129461846) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 945830694041813000) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101304993) (lf 8707908145663846449220) (lf 15101304993) (lf 15101304993)) (lf 115457138689183988937637950)) (node (node (lf 712727) (lf 882782499154460684) (lf 712727) (lf 712727)) (node (lf 15302557893) (lf 7231952416195958210572) (lf 15302557893) (lf 15302557893)) (lf 1117024664621465828) (lf 3391797)) (node (node (lf 1319055) (lf 107764957872176) (lf 1319055) (lf 1319055)) (node (lf 131956429430990) (lf 828755793683021866) (lf 131956429430990) (lf 131956429430990)) (lf 1085498367919587536) (lf 3252619))) (node (node (node (lf 11208302727) (lf 116559910174766) (lf 11208302727) (lf 11208302727)) (node (lf 7315267597) (lf 1004423677142073424) (lf 7315267597) (lf 7315267597)) (node (lf 138003542139083) (lf 8117414170323392626744) (lf 138003542139083) (lf 138003542139083)) (lf 16980599019)) (node (node (lf 44533509398541) (lf 9298239996915272777818) (lf 44533509398541) (lf 44533509398541)) (node (lf 3825655849) (lf 8707709954294892953608) (lf 3825655849) (lf 3825655849)) (lf 7315726437) (lf 2105473)) (node (node (lf 6107144219) (lf 105013292957716) (lf 6107144219) (lf 6107144219)) (node (lf 5436399685) (lf 8707754992490189996044) (lf 5436399685) (lf 5436399685)) (lf 16846250155) (lf 3260747)) (node (node (lf 270353) (lf 882803389875388466) (lf 270353) (lf 270353)) (node (lf 133605092909203) (lf 8707709972986590625834) (lf 133605092909203) (lf 133605092909203)) (lf 16846315699) (lf 85771570872336))) (node (node (node (lf 92918464454789) (lf 1523770) (lf 92918464454789) (lf 92918464454789)) (node (lf 8781505959233624260750) (lf 1099008066416705644) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12839366271999406669852) (lf 8707908139066776682552) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 68726792364093)) (node (node (lf 936836693155233932) (lf 1004400582565707784) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 103916399583387) (lf 8560235080896750436360) (lf 103916399583387) (lf 103916399583387)) (lf 1892455) (lf 3260675)) (node (node (lf 85837127663781805736280084) (lf 1098959680724262932) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 119860593516682) (lf 1098959680723877908) (lf 119860593516682) (lf 119860593516682)) (lf 7584211051) (lf 3424599)) (node (node (lf 100617059377319) (lf 1044936275599810616) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327135043605) (lf 846777889042399280) (lf 64327135043605) (lf 64327135043605)) (lf 139104664461525) (lf 136349106503696)))) (node (node (node (node (lf 1204357) (lf 123155772080156) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 1004417079266902084) (lf 12416524455) (lf 12416524455)) (node (lf 9003002017000365523092) (lf 936856480001851440) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2039929)) (node (node (lf 7453250302387237781643) (lf 131956428636256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094058517) (lf 6789167505832317108232) (lf 4094058517) (lf 4094058517)) (node (lf 778319) (lf 8560181070686570725444) (lf 778319) (lf 778319)) (lf 9445872513900345131228)) (node (node (lf 696341) (lf 1099000913752653832) (lf 696341) (lf 696341)) (node (lf 16912982202) (lf 801717702841729036) (lf 16912982202) (lf 16912982202)) (lf 8121098345) (lf 3490079)) (node (node (lf 8117414155484147122316) (lf 1004410480452206634) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5436465169) (lf 8560280123490093989908) (lf 5436465169) (lf 5436465169)) (lf 111225898279995991999184976) (lf 3211625))) (node (node (node (lf 10000375941) (lf 123156577386536) (lf 10000375941) (lf 10000375941)) (node (lf 128655344124075) (lf 1044943978019749958) (lf 128655344124075) (lf 128655344124075)) (node (lf 16711950549) (lf 1098992666072973360) (lf 16711950549) (lf 16711950549)) (lf 16712114409)) (node (node (lf 9731956875) (lf 136354072559706) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669479) (lf 6936804508817045258248) (lf 135802102669479) (lf 135802102669479)) (node (lf 876645) (lf 9003056051943247773766) (lf 876645) (lf 876645)) (lf 2105567)) (node (node (lf 14429642899) (lf 1004418175020449804) (lf 14429642899) (lf 14429642899)) (node (lf 125358554259588) (lf 8560117989505461846028) (lf 125358554259588) (lf 125358554259588)) (lf 1117024664621449384) (lf 3522871)) (node (node (lf 1269903) (lf 122609505796144) (lf 1269903) (lf 1269903)) (node (lf 1080987069898670224) (lf 990885382684278826) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1990771) (lf 3506553))) (node (node (node (lf 11208417415) (lf 1490998) (lf 11208417415) (lf 11208417415)) (node (lf 26941189349415) (lf 1062972121699680338) (lf 26941189349415) (lf 26941189349415)) (node (lf 8191345281055680184474) (lf 7674728341350577111096) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16846315707)) (node (node (lf 82209907429036952849072136) (lf 107764958093380) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639529) (lf 7748515291257270468616) (lf 8120639529) (lf 8120639529)) (lf 7315693637) (lf 8658034801)) (node (node (lf 12550643867) (lf 1004403881905946644) (lf 12550643867) (lf 12550643867)) (node (lf 5436399625) (lf 765693303735009300) (lf 5436399625) (lf 5436399625)) (lf 8389501035) (lf 3457359)) (node (node (lf 15100813469) (lf 1044932977064927282) (lf 15100813469) (lf 15100813469)) (node (lf 1089990970819895442) (lf 8707746001783609655338) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 8389566579) (lf 8264898028930557345808))) (node (node (node (lf 92368171745412) (lf 1736788) (lf 92368171745412) (lf 92368171745412)) (node (lf 62125695688721) (lf 6936606350433440595976) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709890977949) (lf 8117450201319434911804) (lf 123709890977949) (lf 123709890977949)) (lf 139105067245805)) (node (node (lf 5570207763) (lf 882810539452432392) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109979) (lf 8707908112678497615880) (lf 138001260109979) (lf 138001260109979)) (lf 7047274535) (lf 3326211)) (node (node (lf 103914386186381) (lf 1004400584578973734) (lf 103914386186381) (lf 103914386186381)) (node (lf 100949364644900102929432590) (lf 8117396136133673811988) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7449731119) (lf 3277149)) (node (node (lf 127005875314855) (lf 1099000916973879352) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832804051) (lf 936849882931986480) (lf 14832804051) (lf 14832804051)) (lf 1117027414004498644) (lf 119856431841296)))) (node (node (node (node (lf 80273610948740) (lf 8265096193911231774748) (lf 80273610948740) (lf 80273610948740)) (node (lf 128105521160359) (lf 1004423676336767044) (lf 128105521160359) (lf 128105521160359)) (node (lf 14430134471) (lf 1062957271447273520) (lf 14430134471) (lf 14430134471)) (lf 13872528070710259515448)) (node (node (lf 86321394720907) (lf 119860592590926) (lf 86321394720907) (lf 86321394720907)) (node (lf 7852236857) (lf 8560054936911655288840) (lf 7852236857) (lf 7852236857)) (node (lf 1827023) (lf 8560226106682844512324) (lf 1827023) (lf 1827023)) (lf 9335178535360133824700)) (node (node (lf 85771907383428) (lf 76970042195980) (lf 85771907383428) (lf 85771907383428)) (node (lf 516155) (lf 891789696731316236) (lf 516155) (lf 516155)) (lf 108807751488355205487820840) (lf 3309863)) (node (node (lf 778273) (lf 1044957720505810986) (lf 778273) (lf 778273)) (node (lf 7584096337) (lf 6936741474914936373286) (lf 7584096337) (lf 7584096337)) (lf 132507192107217) (lf 3375473))) (node (node (node (lf 13221666949) (lf 9150404811357684154414) (lf 13221666949) (lf 13221666949)) (node (lf 4094042155) (lf 1098987168514957382) (lf 4094042155) (lf 4094042155)) (node (lf 16644751572) (lf 1062970465587003440) (lf 16644751572) (lf 16644751572)) (lf 17249018041)) (node (node (lf 11745222795) (lf 138553498501216) (lf 11745222795) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 8117396129536604045320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892581) (lf 8707908153360427843666) (lf 1892581) (lf 1892581)) (lf 2056415)) (node (node (lf 963870385950048390) (lf 1044957718492545036) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 127008023109831) (lf 7305757406889440149516) (lf 127008023109831) (lf 127008023109831)) (lf 7181262891) (lf 3547567)) (node (node (lf 1826967) (lf 127556167467056) (lf 1826967) (lf 1826967)) (node (lf 12470512453668972429395) (lf 6936804527508742930474) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 7718199347) (lf 3375485))) (node (node (node (lf 1122313) (lf 119858981978166) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 1044957723861254236) (lf 96218744414351) (lf 96218744414351)) (node (lf 1810525) (lf 9002893914660080746552) (lf 1810525) (lf 1810525)) (lf 9298289549712696230074)) (node (node (lf 114908697059465) (lf 860264503768612872) (lf 114908697059465) (lf 114908697059465)) (node (lf 16644513974) (lf 9002893888271801679880) (lf 16644513974) (lf 16644513974)) (lf 15638241477) (lf 17249050865)) (node (node (lf 12550627467) (lf 1004411578487455764) (lf 12550627467) (lf 12550627467)) (node (lf 7046995977) (lf 882786895388868628) (lf 7046995977) (lf 7046995977)) (lf 139104396091621) (lf 3162451)) (node (node (lf 1376388) (lf 1004406083345154104) (lf 1376388) (lf 1376388)) (node (lf 64327672045651) (lf 8707908131370195288106) (lf 64327672045651) (lf 64327672045651)) (lf 8389566549) (lf 100065222246416))) (node (node (node (lf 5033271307) (lf 1966192) (lf 5033271307) (lf 5033271307)) (node (lf 62125695639569) (lf 8707493781512778776584) (lf 62125695639569) (lf 62125695639569)) (node (lf 139103322218709) (lf 7674737350748855124028) (lf 139103322218709) (lf 139103322218709)) (lf 139105067180221)) (node (node (lf 10403094675) (lf 891787499385962504) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150619963546) (lf 6789068428839538032652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16577798375) (lf 3440913)) (node (node (lf 103914654638229) (lf 1004411579695415334) (lf 103914654638229) (lf 103914654638229)) (node (lf 131405532717255) (lf 9002857866071852417044) (lf 131405532717255) (lf 131405532717255)) (lf 16175194287) (lf 3408225)) (node (node (lf 1035923583082487942) (lf 1004413780195098684) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 134705007206611) (lf 1062950674377408560) (lf 134705007206611) (lf 134705007206611)) (lf 8121147447) (lf 100066027552796)))) (node (node (node (node (lf 4630585349) (lf 95668786282536) (lf 4630585349) (lf 4630585349)) (node (lf 15637749897) (lf 1062957277017636932) (lf 15637749897) (lf 15637749897)) (node (lf 14430036119) (lf 1044943972181000240) (lf 14430036119) (lf 14430036119)) (lf 136905775554793)) (node (node (lf 79174300680324) (lf 123159530176596) (lf 79174300680324) (lf 79174300680324)) (node (lf 1387172460931514388) (lf 846751500763267080) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 106390194929471084095471648) (lf 8560235113882099269700) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 1007735)) (node (node (lf 954848892909928580) (lf 1004403881369075724) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564855) (lf 1044912086343614476) (lf 1564855) (lf 1564855)) (lf 136905372803301) (lf 3359023)) (node (node (lf 778255) (lf 105015708942384) (lf 778255) (lf 778255)) (node (lf 132506252353743) (lf 1044926379994775590) (lf 132506252353743) (lf 132506252353743)) (lf 141303419347153) (lf 3506545))) (node (node (node (lf 4764803079) (lf 117659421818926) (lf 4764803079) (lf 4764803079)) (node (lf 7315365931) (lf 1044957722653294666) (lf 7315365931) (lf 7315365931)) (node (lf 50033349713947) (lf 1099008059235991600) (lf 50033349713947) (lf 50033349713947)) (lf 8389615707)) (node (node (lf 13892968591) (lf 8265123246295321624660) (lf 13892968591) (lf 13892968591)) (node (lf 9076653868811560468630) (lf 7305757404690416893960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990887) (lf 9003074085033454960744) (lf 1990887) (lf 1990887)) (lf 2023615)) (node (node (lf 1261038683465875464) (lf 1099000914021089292) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 117661570228358) (lf 7305793435686459179020) (lf 117661570228358) (lf 117661570228358)) (lf 15906726059) (lf 3293509)) (node (node (lf 1318945) (lf 134155384815664) (lf 1318945) (lf 1318945)) (node (lf 12470512453668972421138) (lf 7231970447087142141994) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 16443662515) (lf 3359103))) (node (node (node (lf 139273) (lf 8043708257722201391158) (lf 139273) (lf 139273)) (node (lf 855780147877691534) (lf 1062977070374420584) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133398294557) (lf 8560226100085774745656) (lf 51133398294557) (lf 51133398294557)) (lf 70926889558109)) (node (node (lf 114909770817673) (lf 1004396184519131144) (lf 114909770817673) (lf 114909770817673)) (node (lf 94905178124558541550600218) (lf 9002902895471056437256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1941733) (lf 17248952545)) (node (node (lf 33537050976269) (lf 1004423673115541524) (lf 33537050976269) (lf 33537050976269)) (node (lf 1486246157188947978) (lf 945837291111579668) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 138554573168874) (lf 3424597)) (node (node (lf 1867908) (lf 1004413779926663224) (lf 1867908) (lf 1867908)) (node (lf 64327135158293) (lf 882803388063301680) (lf 64327135158293) (lf 64327135158293)) (lf 139104664576213) (lf 116557896908816))) (node (node (node (lf 10403029131) (lf 131955220676686) (lf 10403029131) (lf 10403029131)) (node (lf 133603213631667) (lf 7748299118475156291592) (lf 133603213631667) (lf 133603213631667)) (node (lf 1135030266232520916) (lf 8707800054874742849596) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304224719037)) (node (node (lf 14161207443) (lf 990896930509520904) (lf 14161207443) (lf 14161207443)) (node (lf 4094124061) (lf 6936723446222775697420) (lf 4094124061) (lf 4094124061)) (lf 16040911015) (lf 3408153)) (node (node (lf 103914386137229) (lf 1044957720237375526) (lf 103914386137229) (lf 103914386137229)) (node (lf 8781650092566125297862) (lf 8117450179329202356244) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16040911023) (lf 3514795)) (node (node (lf 31339370061863) (lf 1044957721713770556) (lf 31339370061863) (lf 31339370061863)) (node (lf 14832803989) (lf 909830483788398640) (lf 14832803989) (lf 14832803989)) (lf 16712130775) (lf 117658213859356))))) (node (node (node (node (node (lf 1161938600137375748) (lf 113260167282716) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 57728186064937) (lf 1004411581708681284) (lf 57728186064937) (lf 57728186064937)) (node (lf 121510330671253) (lf 1062952873400696880) (lf 121510330671253) (lf 121510330671253)) (lf 16577781943)) (node (node (lf 11476885643) (lf 131955757547606) (lf 11476885643) (lf 11476885643)) (node (lf 4094107699) (lf 6789149491433807593480) (lf 4094107699) (lf 4094107699)) (node (lf 794719) (lf 7674737355146901635140) (lf 794719) (lf 794719)) (lf 139104664527037)) (node (node (lf 1220629) (lf 1062924286098661384) (lf 1220629) (lf 1220629)) (node (lf 8389107741) (lf 7305676342096147333132) (lf 8389107741) (lf 8389107741)) (lf 1908841) (lf 3391773)) (node (node (lf 8117288054694580748428) (lf 860290894329774122) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1712209) (lf 8117513229723985657876) (lf 1712209) (lf 1712209)) (lf 62129722695729) (lf 3260771))) (node (node (node (lf 10000343173) (lf 131952670539816) (lf 10000343173) (lf 10000343173)) (node (lf 102816082649227) (lf 1004413780866187334) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101255893) (lf 990906273405468720) (lf 15101255893) (lf 15101255893)) (lf 141303956283625)) (node (node (lf 3154255887) (lf 123159664394326) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957927) (lf 1044909887320358920) (lf 101717107957927) (lf 101717107957927)) (node (lf 17248821457) (lf 9003056050843736145988) (lf 17248821457) (lf 17248821457)) (lf 2105595)) (node (node (lf 5838659603) (lf 1004410478438940684) (lf 5838659603) (lf 5838659603)) (node (lf 14228693124) (lf 7305739392490930634764) (lf 14228693124) (lf 14228693124)) (lf 1080992019110461608) (lf 3424565)) (node (node (lf 1564833) (lf 122608700391472) (lf 1564833) (lf 1564833)) (node (lf 123159329751184) (lf 846770192460939306) (lf 123159329751184) (lf 123159329751184)) (lf 1153054011731837136) (lf 3375481))) (node (node (node (lf 13355786375) (lf 8265069182209072152622) (lf 13355786375) (lf 13355786375)) (node (lf 7315365901) (lf 1044957723055947856) (lf 7315365901) (lf 7315365901)) (node (lf 138003407855819) (lf 8707709980683172020280) (lf 138003407855819) (lf 138003407855819)) (lf 16980599003)) (node (node (lf 44533509398537) (lf 9298276037806919712880) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120639543) (lf 9002857859474782650376) (lf 8120639543) (lf 8120639543)) (lf 7852597349) (lf 8658067577)) (node (node (lf 6107389979) (lf 122605479002132) (lf 6107389979) (lf 6107389979)) (node (lf 7047012421) (lf 8560226075896518934540) (lf 7047012421) (lf 7047012421)) (lf 15772246187) (lf 3293515)) (node (node (lf 794657) (lf 1004410480989077554) (lf 794657) (lf 794657)) (node (lf 1089990970954121427) (lf 9002857878166480322602) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 16309182643) (lf 6715371526736136437776))) (node (node (node (lf 756683911430455428) (lf 116560715481146) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288719401) (lf 6272523563778688778248) (lf 3288719401) (lf 3288719401)) (node (lf 12839492374438441811996) (lf 9003074058645175894072) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 114852675792889672658419772)) (node (node (lf 936836693155233928) (lf 860288693024784392) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 138001394393259) (lf 9002956938666584981512) (lf 138001394393259) (lf 138001394393259)) (lf 7449944167) (lf 3285391)) (node (node (lf 86322065875085) (lf 1099000914557960212) (lf 86322065875085) (lf 86322065875085)) (node (lf 128656686538890) (lf 6936804515414115024916) (lf 128656686538890) (lf 128656686538890)) (lf 7584211047) (lf 3473751)) (node (node (lf 96218610196615) (lf 1044957721445335096) (lf 96218610196615) (lf 96218610196615)) (node (lf 12544308438262509879364) (lf 882806686598234160) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 9298276040563618513108) (lf 138548129792016)))) (node (node (node (node (lf 1138823) (lf 136349911810076) (lf 1138823) (lf 1138823)) (node (lf 11342766217) (lf 945863680263340100) (lf 11342766217) (lf 11342766217)) (node (lf 1761367) (lf 945863679390810160) (lf 1761367) (lf 1761367)) (lf 66528306077753)) (node (node (lf 1155085) (lf 136355548954736) (lf 1155085) (lf 1155085)) (node (lf 7852236851) (lf 6936741458422261956616) (lf 7852236851) (lf 7852236851)) (node (lf 1843423) (lf 8707755023276515573828) (lf 1843423) (lf 1843423)) (lf 9445872513900345131196)) (node (node (lf 5704491029) (lf 860268902083624972) (lf 5704491029) (lf 5704491029)) (node (lf 138551150198940) (lf 828739301008605196) (lf 138551150198940) (lf 138551150198940)) (lf 66528037642281) (lf 3522847)) (node (node (lf 8117414157133615890572) (lf 1004411579963850794) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 62128917192783) (lf 9003001981259928535060) (lf 62128917192783) (lf 62128917192783)) (lf 111225898279995991998988336) (lf 3244397))) (node (node (node (lf 1155205) (lf 131952670539816) (lf 1155205) (lf 1155205)) (node (lf 128654538793098) (lf 1044943972181205062) (lf 128654538793098) (lf 128654538793098)) (node (lf 136354475983060) (lf 990907372917112880) (lf 136354475983060) (lf 136354475983060)) (lf 136905641238713)) (node (node (lf 9731956871) (lf 138553095848026) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669463) (lf 7231952413996934955016) (lf 135802102669463) (lf 135802102669463)) (node (lf 942181) (lf 8707908152260916215888) (lf 942181) (lf 942181)) (lf 2105535)) (node (node (lf 12282159239) (lf 1004423672578670604) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 8707691942095406694412) (lf 1630279) (lf 1630279)) (lf 1925227) (lf 3359035)) (node (node (lf 1564827) (lf 122609640030256) (lf 1564827) (lf 1564827)) (node (lf 131956429430928) (lf 1044928579018031146) (lf 131956429430928) (lf 131956429430928)) (lf 7852679251) (lf 3539321))) (node (node (node (lf 13355901063) (lf 113261912113206) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122169870) (lf 1098993765584724050) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9224371956933029675162) (lf 7748515317645549535288) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16846250203)) (node (node (lf 82209907429036952849055752) (lf 127558314950719) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 136901614297257) (lf 8117450172732132589576) (lf 136901614297257) (lf 136901614297257)) (lf 7852564549) (lf 8658034785)) (node (node (lf 14698127515) (lf 1004406080929234964) (lf 14698127515) (lf 14698127515)) (node (lf 7047012361) (lf 6789167512429386874900) (lf 7047012361) (lf 7047012361)) (lf 8389533805) (lf 3490127)) (node (node (lf 15100813457) (lf 1044957721042681906) (lf 15100813457) (lf 15100813457)) (node (lf 1089990970954113170) (lf 8560181056392919564330) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 68727597867093) (lf 8855193839290336739344))) (node (node (node (lf 92368641532038) (lf 1753174) (lf 92368641532038) (lf 92368641532038)) (node (lf 3288670225) (lf 7231754255613330292744) (lf 3288670225) (lf 3288670225)) (node (lf 139103053766869) (lf 8560172059089269456956) (lf 139103053766869) (lf 139103053766869)) (lf 139105067245789)) (node (node (lf 5570256915) (lf 882780300131205128) (lf 5570256915) (lf 5570256915)) (node (lf 7010609527555859234970) (lf 9003056017858387312648) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7986798631) (lf 3350935)) (node (node (lf 121506572230797) (lf 1004403883113906214) (lf 121506572230797) (lf 121506572230797)) (node (lf 114912858300615) (lf 8707691946493453205524) (lf 114912858300615) (lf 114912858300615)) (lf 16175194347) (lf 3293533)) (node (node (lf 127004935774343) (lf 882810542942093372) (lf 127004935774343) (lf 127004935774343)) (node (lf 14295916741) (lf 945857082320945200) (lf 14295916741) (lf 14295916741)) (lf 1135041812513980628) (lf 123154966773776)))) (node (node (node (node (lf 1089541) (lf 8855392004271011168284) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 1044942878508122180) (lf 128104447402121) (lf 128104447402121)) (node (lf 16577650899) (lf 1098986069003108400) (lf 16577650899) (lf 16577650899)) (lf 13872496543863466164280)) (node (node (lf 86321394720901) (lf 123159127523406) (lf 86321394720901) (lf 86321394720901)) (node (lf 7852204053) (lf 8707628889501600137224) (lf 7852204053) (lf 7852204053)) (node (lf 1843297) (lf 8707800059272789360708) (lf 1843297) (lf 1843297)) (lf 9445872510601273245884)) (node (node (lf 954848892909928580) (lf 76972189679628) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516151) (lf 936825693676109836) (lf 516151) (lf 516151)) (lf 136905372803303) (lf 3326247)) (node (node (lf 221207) (lf 1098983323848310826) (lf 221207) (lf 221207)) (node (lf 6510223377) (lf 828753594659766310) (lf 6510223377) (lf 6510223377)) (lf 132507192074449) (lf 3441009))) (node (node (node (lf 1613957) (lf 9297996778346138517550) (lf 1613957) (lf 1613957)) (node (lf 3288686605) (lf 1099000917913403462) (lf 3288686605) (lf 3288686605)) (node (lf 16644833494) (lf 1098999263142838320) (lf 16644833494) (lf 16644833494)) (lf 16712016057)) (node (node (lf 13892706443) (lf 136355548954736) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925158) (lf 8560117987306438590472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925349) (lf 9003056058540317540434) (lf 1925349) (lf 1925349)) (lf 2056383)) (node (node (lf 3825377289) (lf 1062972117002059788) (lf 3825377289) (lf 3825377289)) (node (lf 118211393151111) (lf 7674692288364302270476) (lf 118211393151111) (lf 118211393151111)) (lf 16040960235) (lf 3178821)) (node (node (lf 1564815) (lf 127558314950704) (lf 1564815) (lf 1564815)) (node (lf 12470404365078758055954) (lf 7231952432688632627242) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 16577896691) (lf 3391869))) (node (node (node (lf 1140924423) (lf 123157516910646) (lf 1140924423) (lf 1140924423)) (node (lf 131403384971431) (lf 1062972122370768988) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332555817045) (lf 7674737348549831868472) (lf 53332555817045) (lf 53332555817045)) (lf 2072701)) (node (node (lf 88520417976457) (lf 1004379691844468744) (lf 88520417976457) (lf 88520417976457)) (node (lf 136351858475176) (lf 7674737322161552801800) (lf 136351858475176) (lf 136351858475176)) (lf 1908965) (lf 17249050849)) (node (node (lf 14698111115) (lf 1004413777510744084) (lf 14698111115) (lf 14698111115)) (node (lf 7047094281) (lf 891794094777827348) (lf 7047094281) (lf 7047094281)) (lf 1135039063399416036) (lf 3195219)) (node (node (lf 1867944) (lf 1004410481391730744) (lf 1867944) (lf 1867944)) (node (lf 51132995624981) (lf 9003074050948594499626) (lf 51132995624981) (lf 51132995624981)) (lf 112434676557187077582389332) (lf 9150404794865009737744))) (node (node (node (lf 5033287691) (lf 2031736) (lf 5033287691) (lf 5033287691)) (node (lf 11216124826914795094032) (lf 666607514862911496) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709890928797) (lf 8560181066288524214332) (lf 123709890928797) (lf 123709890928797)) (lf 139105067049149)) (node (node (lf 12013707411) (lf 1004411577682149384) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 8559955859918876213260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15638257863) (lf 3457297)) (node (node (lf 103914654638221) (lf 1004413778718703654) (lf 103914654638221) (lf 103914654638221)) (node (lf 113813078204559) (lf 7305793440084505690132) (lf 113813078204559) (lf 113813078204559)) (lf 16040943823) (lf 3440993)) (node (node (lf 1035927981128999046) (lf 1004418178241675324) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 121510330785941) (lf 1098979471933243440) (lf 121510330785941) (lf 121510330785941)) (lf 7986667575) (lf 1277980)))) (node (node (node (node (lf 1409392645) (lf 100066832859176) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160329) (lf 1062957271447494724) (lf 128105521160329) (lf 128105521160329)) (node (lf 16577650839) (lf 1062958370958917680) (lf 16577650839) (lf 16577650839)) (lf 16712130805)) (node (node (lf 85771571798154) (lf 131955623329876) (lf 85771571798154) (lf 85771571798154)) (node (lf 1499191) (lf 882780298319101960) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450596896) (lf 9002956971651933814852) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 974959)) (node (node (lf 116558702747780) (lf 860290892316508172) (lf 116558702747780) (lf 116558702747780)) (node (lf 1564847) (lf 1062926485121531916) (lf 1564847) (lf 1564847)) (lf 132506789388457) (lf 3408175)) (node (node (lf 86441664369572614215221262) (lf 122607894986800) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 123709085573265) (lf 8560118003799113007142) (lf 123709085573265) (lf 123709085573265)) (lf 141303419314385) (lf 3539313))) (node (node (node (lf 4765048839) (lf 123156980039726) (lf 4765048839) (lf 4765048839)) (node (lf 7315218445) (lf 1062972121162809418) (lf 7315218445) (lf 7315218445)) (node (lf 104576584825608357357961242) (lf 8707709977384637136946) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8389615675)) (node (node (lf 9346855575561) (lf 8855446081551400173658) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515577) (lf 7674692286165279014920) (lf 1515577) (lf 1515577)) (lf 1990891) (lf 1958111)) (node (node (lf 1261038684136980488) (lf 860278798225293332) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 126457663250566) (lf 8560172032700990390284) (lf 126457663250566) (lf 126457663250566)) (lf 16040943819) (lf 3342661)) (node (node (lf 270365) (lf 860288695843356722) (lf 270365) (lf 270365)) (node (lf 120410953392339) (lf 7305757423382114566186) (lf 120410953392339) (lf 120410953392339)) (lf 16577880275) (lf 3383707))) (node (node (node (lf 2751602697) (lf 8265123229802647207990) (lf 2751602697) (lf 2751602697)) (node (lf 1071961176664260774) (lf 1099005860212703327) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725987057749) (lf 8707800052675719594040) (lf 68725987057749) (lf 68725987057749)) (lf 68727329366109)) (node (node (lf 720655664502898824) (lf 105012487651336) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103916399648939) (lf 8560226073697495678984) (lf 103916399648939) (lf 103916399648939)) (lf 16443547845) (lf 3162371)) (node (node (lf 51129237020685) (lf 1044916484390510612) (lf 51129237020685) (lf 51129237020685)) (node (lf 12175328519692063694858) (lf 990873288056373268) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 138554371817700) (lf 3490133)) (node (node (lf 1368103) (lf 1004418177973239864) (lf 1368103) (lf 1368103)) (node (lf 64327672045637) (lf 936846584397054000) (lf 64327672045637) (lf 64327672045637)) (lf 139104933028069) (lf 117657408552976))) (node (node (node (lf 11476770955) (lf 136353267253326) (lf 11476770955) (lf 11476770955)) (node (lf 102266796662930) (lf 8117233999950018412552) (lf 102266796662930) (lf 102266796662930)) (node (lf 1008927827197329564) (lf 8560280145480326545468) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 141304224653533)) (node (node (lf 12013756563) (lf 1004423672310235144) (lf 12013756563) (lf 12013756563)) (node (lf 4094124061) (lf 765688905688498188) (lf 4094124061) (lf 4094124061)) (lf 16577781959) (lf 3424537)) (node (node (lf 121506572181645) (lf 1062954526560845862) (lf 121506572181645) (lf 121506572181645)) (node (lf 8191291231262545068174) (lf 8560172037099036901396) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16040714415) (lf 3539297)) (node (node (lf 26940786663433) (lf 1062972120223285308) (lf 26940786663433) (lf 26940786663433)) (node (lf 16443416773) (lf 936852081955274800) (lf 16443416773) (lf 16443416773)) (lf 16712130743) (lf 123155772080156))))) (node (node (node (node (node (lf 1106053) (lf 116558702215196) (lf 1106053) (lf 1106053)) (node (lf 57727649128457) (lf 909834883244310596) (lf 57727649128457) (lf 57727649128457)) (node (lf 134705007206549) (lf 1098981670956531760) (lf 134705007206549) (lf 134705007206549)) (lf 16577650871)) (node (node (lf 13624369291) (lf 136353804124246) (lf 13624369291) (lf 13624369291)) (node (lf 3825623061) (lf 6936723444023752441864) (lf 3825623061) (lf 3825623061)) (node (lf 778331) (lf 7748524331441874059332) (lf 778331) (lf 778331)) (lf 139104664395965)) (node (node (lf 237589) (lf 1062972116733624328) (lf 237589) (lf 237589)) (node (lf 139100906021021) (lf 8560054939110678544396) (lf 139100906021021) (lf 139100906021021)) (lf 8121032807) (lf 3522845)) (node (node (lf 8117414157133615939732) (lf 882810541734133802) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 6510223439) (lf 8560235087493820203028) (lf 6510223439) (lf 6510223439)) (lf 62129722499121) (lf 3309923))) (node (node (node (lf 1122437) (lf 136350717116456) (lf 1122437) (lf 1122437)) (node (lf 129205167055019) (lf 1004418178912763974) (lf 129205167055019) (lf 129205167055019)) (node (lf 16711868629) (lf 1044949469739221040) (lf 16711868629) (lf 16711868629)) (lf 17249018101)) (node (node (lf 5301739535) (lf 123159932829786) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957911) (lf 1062924286098276360) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101206689) (lf 8560226107782356140102) (lf 15101206689) (lf 15101206689)) (lf 2105591)) (node (node (lf 5838921751) (lf 891789698409218060) (lf 5838921751) (lf 5838921751)) (node (lf 15302434948) (lf 7674674273965792755724) (lf 15302434948) (lf 15302434948)) (lf 1117020816129425576) (lf 3359031)) (node (node (lf 1826977) (lf 108858027065392) (lf 1826977) (lf 1826977)) (node (lf 131955422773392) (lf 882798990016774186) (lf 131955422773392) (lf 131955422773392)) (lf 1153054011731804368) (lf 3424633))) (node (node (node (lf 11208351879) (lf 9150512897748741242926) (lf 11208351879) (lf 11208351879)) (node (lf 1351139265865924620) (lf 1044950569250971730) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 138003407855771) (lf 9002857885863061717048) (lf 138003407855771) (lf 138003407855771)) (lf 16980598971)) (node (node (lf 82209907356971112272592904) (lf 105015709261880) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 466985) (lf 7305793433487435923464) (lf 466985) (lf 466985)) (lf 7047258181) (lf 8658067569)) (node (node (lf 10537361555) (lf 1004400583371014164) (lf 10537361555) (lf 10537361555)) (node (lf 4765294601) (lf 8707908114877520871436) (lf 4765294601) (lf 4765294601)) (lf 9224444023324234301610) (lf 3359055)) (node (node (lf 6509830161) (lf 1004411580500721714) (lf 6509830161) (lf 6509830161)) (node (lf 981902380739747986) (lf 7305793452179133595690) (lf 981902380739747986) (lf 981902380739747986)) (lf 9224480056519836713138) (lf 92368640737296))) (node (node (node (lf 79174032212100) (lf 116560715481146) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719377) (lf 630578717843881992) (lf 3288719377) (lf 3288719377)) (node (lf 123709890978005) (lf 7305793462074738245692) (lf 123709890978005) (lf 123709890978005)) (lf 114852675792889672658288700)) (node (node (lf 936836693155217544) (lf 860290892048072712) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 102816351084699) (lf 8560280116893024223240) (lf 102816351084699) (lf 102816351084699)) (lf 7986815079) (lf 3293443)) (node (node (lf 103914386186389) (lf 105014500917286) (lf 103914386186389) (lf 103914386186389)) (node (lf 128657491845258) (lf 7231952420594004721684) (lf 128657491845258) (lf 128657491845258)) (lf 7584211023) (lf 3359067)) (node (node (lf 127005338443943) (lf 1062972119954849848) (lf 127005338443943) (lf 127005338443943)) (node (lf 12544308438262509879316) (lf 891813885987192880) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1135043461982863588) (lf 113259361976336)))) (node (node (node (node (lf 1204359) (lf 138548935098396) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 1004418178778546244) (lf 15637749927) (lf 15637749927)) (node (lf 12618104422856248672278) (lf 990899676335603760) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 13872528070710259515496)) (node (node (lf 1946296333) (lf 138554572243056) (lf 1946296333) (lf 1946296333)) (node (lf 7852154901) (lf 7231889363602151653384) (lf 7852154901) (lf 7852154901)) (node (lf 1827035) (lf 9002902928456405270596) (lf 1827035) (lf 1827035)) (lf 9445872513900345000124)) (node (node (lf 117108525670547) (lf 1004384090159480844) (lf 117108525670547) (lf 117108525670547)) (node (lf 138551150198940) (lf 846753699786522636) (lf 138551150198940) (lf 138551150198940)) (lf 7584161833) (lf 3162407)) (node (node (lf 270359) (lf 1004413778987139114) (lf 270359) (lf 270359)) (node (lf 53331750412305) (lf 8707908119275567382548) (lf 53331750412305) (lf 53331750412305)) (lf 111225898279995991730552880) (lf 3260781))) (node (node (node (lf 13221601413) (lf 136350717116456) (lf 13221601413) (lf 13221601413)) (node (lf 128655344099466) (lf 1044957722384859206) (lf 128655344099466) (lf 128655344099466)) (node (lf 15034138836) (lf 1098993765584617520) (lf 15034138836) (lf 15034138836)) (lf 16712114361)) (node (node (lf 11745239183) (lf 131956428636256) (lf 11745239183) (lf 11745239183)) (node (lf 100617327796375) (lf 7305739390291907379208) (lf 100617327796375) (lf 100617327796375)) (node (lf 942187) (lf 8560280157574954451026) (lf 942187) (lf 942187)) (lf 2056439)) (node (node (lf 14429642887) (lf 1044940126306500620) (lf 14429642887) (lf 14429642887)) (node (lf 5839118407) (lf 9002839847275296391180) (lf 5839118407) (lf 5839118407)) (lf 7315742795) (lf 3391803)) (node (node (lf 1826971) (lf 120959097602096) (lf 1826971) (lf 1826971)) (node (lf 1728595) (lf 1062942977795948586) (lf 1728595) (lf 1728595)) (lf 7852679219) (lf 3187075))) (node (node (node (lf 13356032135) (lf 116560447045686) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122137102) (lf 1044956072647655516) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9224371956933029609626) (lf 8560172056890246201400) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 16846250171)) (node (node (lf 79724190736521) (lf 127556167467103) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416630952) (lf 8560172030501967134728) (lf 12416630952) (lf 12416630952)) (lf 15906709733) (lf 8657969249)) (node (node (lf 12550627475) (lf 882786897200971796) (lf 12550627475) (lf 12550627475)) (node (lf 7047094341) (lf 828743699055116308) (lf 7047094341) (lf 7047094341)) (lf 13429788193594314408036) (lf 3539279)) (node (node (lf 123156108116112) (lf 1099000916571226162) (lf 123156108116112) (lf 123156108116112)) (node (lf 1744981) (lf 8560226092389193351210) (lf 1744981) (lf 1744981)) (lf 8389599349) (lf 9150341744470226436112))) (node (node (node (lf 92368641532036) (lf 1785946) (lf 92368641532036) (lf 92368641532036)) (node (lf 7583703081) (lf 7305541231908302716936) (lf 7583703081) (lf 7583703081)) (node (lf 121510733455517) (lf 8707746011679214305340) (lf 121510733455517) (lf 121510733455517)) (lf 139105067245757)) (node (node (lf 5570453523) (lf 1004410478170505224) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150620029098) (lf 6272559594774731063308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 6912794663) (lf 3326221)) (node (node (lf 121508719730843) (lf 860290894061338662) (lf 121508719730843) (lf 121508719730843)) (node (lf 131405666967751) (lf 9002839851673342902292) (lf 131405666967751) (lf 131405666967751)) (lf 16175194343) (lf 3318163)) (node (node (lf 819750800968704134) (lf 1004410481660166204) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 16443416787) (lf 990893079265738800) (lf 16443416787) (lf 16443416787)) (lf 1135043461982748884) (lf 131951059927056)))) (node (node (node (node (lf 872488965) (lf 8043744272225569259548) (lf 872488965) (lf 872488965)) (node (lf 12416524425) (lf 1044942872669577284) (lf 12416524425) (lf 12416524425)) (node (lf 14430134423) (lf 936857579513495600) (lf 14430134423) (lf 14430134423)) (lf 13872528070710259417144)) (node (node (lf 702640716170477700) (lf 131955220676686) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852236821) (lf 801715503818473480) (lf 7852236821) (lf 7852236821)) (node (lf 12986944728738600452128) (lf 9002947964452679057476) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 1056887)) (node (node (lf 116558702747794) (lf 122604942131212) (lf 116558702747794) (lf 116558702747794)) (node (lf 516143) (lf 945832893065068556) (lf 516143) (lf 516143)) (lf 132506789404841) (lf 3424553)) (node (node (lf 188431) (lf 1099000916034355242) (lf 188431) (lf 188431)) (node (lf 7583965201) (lf 846767993437683750) (lf 7583965201) (lf 7583965201)) (lf 141303419347177) (lf 3457393))) (node (node (node (lf 1105927) (lf 1425454) (lf 1105927) (lf 1105927)) (node (lf 7315267627) (lf 1004418179181199434) (lf 7315267627) (lf 7315267627)) (node (lf 16644833492) (lf 1062977062656868400) (lf 16644833492) (lf 16644833492)) (lf 9445854497302812360888)) (node (node (lf 11745222791) (lf 138554572243056) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 8707691939896383438856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990885) (lf 8707908158857985982556) (lf 1990885) (lf 1990885)) (lf 2023663)) (node (node (lf 1261025489326342152) (lf 1098983321835044876) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 127007486173319) (lf 8560136003903971360780) (lf 127007486173319) (lf 127007486173319)) (lf 16846266603) (lf 3195205)) (node (node (lf 1826959) (lf 129749620613168) (lf 1826959) (lf 1826959)) (node (lf 12470512451469814947858) (lf 8560118005998136262698) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 16846332147) (lf 3416479))) (node (node (node (lf 73735) (lf 131953610063926) (lf 73735) (lf 73735)) (node (lf 131403384971407) (lf 1099000919389798492) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725987057755) (lf 8560181064089500958776) (lf 68725987057755) (lf 68725987057755)) (lf 68727732084829)) (node (node (lf 114908697043081) (lf 1004384089891045384) (lf 114908697043081) (lf 114908697043081)) (node (lf 16644513960) (lf 8560181037701221892104) (lf 16644513960) (lf 16644513960)) (lf 16443613413) (lf 17249018097)) (node (node (lf 14698373275) (lf 1004417076045676564) (lf 14698373275) (lf 14698373275)) (node (lf 1486246157188972619) (lf 909808493555744788) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 1135039063399416036) (lf 3227987)) (node (node (lf 15302197380) (lf 891813887665029176) (lf 15302197380) (lf 15302197380)) (node (lf 64327135158341) (lf 828760191729549360) (lf 64327135158341) (lf 64327135158341)) (lf 139104933028083) (lf 1179664))) (node (node (node (lf 5033517067) (lf 2064508) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 7231790284410349322248) (lf 1466419) (lf 1466419)) (node (lf 139103322218653) (lf 8707755018878469062716) (lf 139103322218653) (lf 139103322218653)) (lf 141304224719085)) (node (node (lf 14161191059) (lf 1004417075240370184) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 8707529812508821061644) (lf 1548349) (lf 1548349)) (lf 15638257831) (lf 3522833)) (node (node (lf 121506840682637) (lf 1004417077253636134) (lf 121506840682637) (lf 121506840682637)) (node (lf 131405532717199) (lf 7674728321559367811092) (lf 131405532717199) (lf 131405532717199)) (lf 16040943791) (lf 3473761)) (node (node (lf 1035927981531652230) (lf 1004423675799896124) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832804037) (lf 882808885621522480) (lf 14832804037) (lf 14832804037)) (lf 16712130803) (lf 113260167282716)))) (node (node (node (node (lf 4630618117) (lf 100066832859176) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962468488) (lf 1062972120760156228) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 135804116164807) (lf 1098987168514752560) (lf 135804116164807) (lf 135804116164807)) (lf 136905775554745)) (node (node (lf 85771370446980) (lf 136353669906516) (lf 85771370446980) (lf 85771370446980)) (node (lf 65424633258023) (lf 891787497708060680) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101305041) (lf 8560280149878373056580) (lf 15101305041) (lf 15101305041)) (lf 974943)) (node (node (lf 1237015) (lf 1004406080392364044) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 1098955282677366796) (lf 1613893) (lf 1613893)) (lf 136904835899561) (lf 3326257)) (node (node (lf 1319067) (lf 105015977410608) (lf 1319067) (lf 1319067)) (node (lf 132505178595473) (lf 7231970444888118886438) (lf 132505178595473) (lf 132505178595473)) (lf 9445818464107210014928) (lf 3277173))) (node (node (node (lf 9597689991) (lf 131953073193006) (lf 9597689991) (lf 9597689991)) (node (lf 4094042125) (lf 1099000918181838922) (lf 4094042125) (lf 4094042125)) (node (lf 104576584825608357357895706) (lf 7231970454783723536440) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8255135803)) (node (node (lf 26939175837705) (lf 9150593986731289870426) (lf 26939175837705) (lf 26939175837705)) (node (lf 466999) (lf 8117414143935113560072) (lf 466999) (lf 466999)) (lf 133056612319460) (lf 1958079)) (node (node (lf 1261038684136964104) (lf 1004393986301149204) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 126458200121478) (lf 8707745985290935238668) (lf 126458200121478) (lf 126458200121478)) (lf 16040943787) (lf 3162443)) (node (node (lf 2214830097) (lf 1004403883919212594) (lf 2214830097) (lf 2214830097)) (node (lf 133605092925651) (lf 7674692304856976687146) (lf 133605092925651) (lf 133605092925651)) (lf 16577880243) (lf 3441023))) (node (node (node (lf 335881) (lf 8855419040162426601526) (lf 335881) (lf 335881)) (node (lf 1071961176664260750) (lf 1099005867393450088) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332555767837) (lf 9002956965054864048184) (lf 53332555767837) (lf 53332555767837)) (lf 68727329366077)) (node (node (lf 7674566190327676371080) (lf 122604673695752) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 103916399648923) (lf 8707800026287440527368) (lf 103916399648923) (lf 103916399648923)) (lf 2007269) (lf 3195139)) (node (node (lf 51131384569877) (lf 1044957719029415956) (lf 51131384569877) (lf 51131384569877)) (node (lf 129207314800843) (lf 1044916484390125588) (lf 129207314800843) (lf 129207314800843)) (lf 138554573168868) (lf 3359063)) (node (node (lf 10847144907794660253702) (lf 990896933730746424) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 51132995510293) (lf 1044932977064558640) (lf 51132995510293) (lf 51132995510293)) (lf 139104933028053) (lf 123154966773776))) (node (node (node (lf 13624254603) (lf 131955623329876) (lf 13624254603) (lf 13624254603)) (node (lf 133053390700723) (lf 8559955857719852957704) (lf 133053390700723) (lf 133053390700723)) (node (lf 1135030266232520860) (lf 8707908141265799938108) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304224653501)) (node (node (lf 14161240211) (lf 1044940126038065160) (lf 14161240211) (lf 14161240211)) (node (lf 8389107771) (lf 6789167508031340363788) (lf 8389107771) (lf 8389107771)) (lf 16577781927) (lf 3490073)) (node (node (lf 121508719730837) (lf 1098983323579875366) (lf 121508719730837) (lf 121508719730837)) (node (lf 8781650092566125297806) (lf 8707745989688981749780) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8855513644349823500462) (lf 3162467)) (node (node (lf 57727649128487) (lf 1099000917242314812) (lf 57727649128487) (lf 57727649128487)) (node (lf 14295802005) (lf 945859281344233520) (lf 14295802005) (lf 14295802005)) (lf 16577880279) (lf 131951865233436))))) (node (node (node (node (node (lf 1138821) (lf 117658213859356) (lf 1138821) (lf 1138821)) (node (lf 89464347826477860678582280) (lf 1004413780731969604) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 134704470204565) (lf 891820483057057840) (lf 134704470204565) (lf 134704470204565)) (lf 9150697582724241866934)) (node (node (lf 13624500363) (lf 131956025983066) (lf 13624500363) (lf 13624500363)) (node (lf 7852204083) (lf 765686706665242632) (lf 7852204083) (lf 7852204083)) (node (lf 778327) (lf 8117459212916736180292) (lf 778327) (lf 778327)) (lf 139104127525053)) (node (node (lf 5704491029) (lf 1098953083654496264) (lf 5704491029) (lf 5704491029)) (node (lf 12685099164) (lf 8707628891700623392780) (lf 12685099164) (lf 12685099164)) (lf 8121032805) (lf 3359007)) (node (node (lf 8117414157133615939724) (lf 882798991828877354) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7583965263) (lf 9002956945263654748180) (lf 7583965263) (lf 7583965263)) (lf 62129454063665) (lf 3342691))) (node (node (node (lf 13221568645) (lf 138549740404776) (lf 13221568645) (lf 13221568645)) (node (lf 102266259726474) (lf 1004423676470984774) (lf 102266259726474) (lf 102266259726474)) (node (lf 16711950551) (lf 1062963868517138480) (lf 16711950551) (lf 16711950551)) (lf 141303956283577)) (node (node (lf 5301985295) (lf 131956025983066) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 1098953083654111240) (lf 135802102669491) (lf 135802102669491)) (node (lf 9445746397716005126304) (lf 8707908146763358076998) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 2105583)) (node (node (lf 12282159251) (lf 1004411577950584844) (lf 12282159251) (lf 12282159251)) (node (lf 125358554259588) (lf 8117396131735627300876) (lf 125358554259588) (lf 125358554259588)) (lf 1117024664621465768) (lf 3424567)) (node (node (lf 1269911) (lf 122609103093808) (lf 1269911) (lf 1269911)) (node (lf 1080987069898670224) (lf 936842186350526506) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1153054011597586640) (lf 3449251))) (node (node (node (lf 13355835527) (lf 9298140893534214635566) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 1044957723190165586) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675210) (lf 7305793459875714990136) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16846315739)) (node (node (lf 82209907429028706310520840) (lf 122608700391487) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 991289) (lf 7674728314962298044424) (lf 991289) (lf 991289)) (lf 7852630117) (lf 8658067553)) (node (node (lf 10537361547) (lf 860288693830090772) (lf 10537361547) (lf 10537361547)) (node (lf 7047094343) (lf 747678905225494548) (lf 7047094343) (lf 7047094343)) (lf 1941613) (lf 3440975)) (node (node (lf 10805813393) (lf 1044940128856637490) (lf 10805813393) (lf 10805813393)) (node (lf 1089988771796639890) (lf 8560172049193664806954) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 2007157) (lf 92368640737296))) (node (node (node (lf 756683911430455428) (lf 1687630) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583703087) (lf 6789032397843495747592) (lf 7583703087) (lf 7583703087)) (node (lf 139103322218715) (lf 7674728343549600366652) (lf 139103322218715) (lf 139103322218715)) (lf 114852675792889672121417788)) (node (node (lf 1204243) (lf 1004406080123928584) (lf 1204243) (lf 1204243)) (node (lf 138001260109995) (lf 9003001974662858768392) (lf 138001260109995) (lf 138001260109995)) (lf 7047274567) (lf 3318163)) (node (node (lf 121506572230805) (lf 860285396503117862) (lf 121506572230805) (lf 121506572230805)) (node (lf 1053962173398212746) (lf 7748461254658811691028) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 7584210991) (lf 3178845)) (node (node (lf 100616656707719) (lf 1098983324787834936) (lf 100616656707719) (lf 100616656707719)) (node (lf 12544308438262509764628) (lf 909828284765110320) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 1135043461982863572) (lf 116557896908816)))) (node (node (node (node (lf 1204363) (lf 8043708243428550230044) (lf 1204363) (lf 1204363)) (node (lf 101716168335497) (lf 990899676537126980) (lf 101716168335497) (lf 101716168335497)) (node (lf 12618104422856248573974) (lf 1044942872669356080) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 113643749955258445950943288)) (node (node (lf 9887580933094851559428) (lf 138555109113976) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4094107669) (lf 7305676339897124077576) (lf 4094107669) (lf 4094107669)) (node (lf 1827031) (lf 7748569367438147846212) (lf 1827031) (lf 1827031)) (lf 9445872513899808129212)) (node (node (lf 117108525670533) (lf 860278797688422412) (lf 117108525670533) (lf 117108525670533)) (node (lf 16912982172) (lf 882782497342357516) (lf 16912982172) (lf 16912982172)) (lf 8121032745) (lf 3211559)) (node (node (lf 270351) (lf 1044928579018416170) (lf 270351) (lf 270351)) (node (lf 62127843434513) (lf 9003056024455457079316) (lf 62127843434513) (lf 62127843434513)) (lf 132507192107241) (lf 3285391))) (node (node (node (lf 1220741) (lf 100067235512366) (lf 1220741) (lf 1220741)) (node (lf 1053944579064422538) (lf 1062972120894373958) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 136354475983060) (lf 1044956066809086000) (lf 136354475983060) (lf 136354475983060)) (lf 17249018089)) (node (node (lf 13892722831) (lf 136354475212896) (lf 13892722831) (lf 13892722831)) (node (lf 135801968418983) (lf 7674674271766769500168) (lf 135801968418983) (lf 135801968418983)) (node (lf 1594336947366314084) (lf 9003002015344788996178) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 2056431)) (node (node (lf 14429905047) (lf 1044912086343999500) (lf 14429905047) (lf 14429905047)) (node (lf 5302181895) (lf 7231970430594467725324) (lf 5302181895) (lf 5302181895)) (lf 7315742763) (lf 3350935)) (node (node (lf 1237135) (lf 122610311200816) (lf 1237135) (lf 1237135)) (node (lf 50033618231379) (lf 1098971775351783466) (lf 50033618231379) (lf 50033618231379)) (lf 7986896947) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 117659958689846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943849737030778894) (lf 1044956066809110620) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9224371956382669815962) (lf 8707746009480191049784) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16846119099)) (node (node (lf 114908697059469) (lf 129757338239039) (lf 114908697059469) (lf 114908697059469)) (node (lf 136351858475176) (lf 8707745983091911983112) (lf 136351858475176) (lf 136351858475176)) (lf 16443580645) (lf 17249050873)) (node (node (lf 14698111123) (lf 1004410478975811604) (lf 14698111123) (lf 14698111123)) (node (lf 5436383241) (lf 846758097833033748) (lf 5436383241) (lf 5436383241)) (lf 139104396091627) (lf 3211601)) (node (node (lf 15369314437) (lf 860290895269298232) (lf 15369314437) (lf 15369314437)) (node (lf 51132995625029) (lf 8707800044979138199594) (lf 51132995625029) (lf 51132995625029)) (lf 8121131093) (lf 95667175669776))) (node (node (node (lf 2885787659) (lf 1835104) (lf 2885787659) (lf 2885787659)) (node (lf 7583703057) (lf 8559919828922833928200) (lf 7583703057) (lf 7583703057)) (node (lf 139103053766813) (lf 9002893916859104002108) (lf 139103053766813) (lf 139103053766813)) (lf 139105067180253)) (node (node (lf 10134659219) (lf 891817738707189768) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 666609713886167052) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16040927463) (lf 3375377)) (node (node (lf 88521223348365) (lf 1004410480183771174) (lf 88521223348365) (lf 88521223348365)) (node (lf 114912858267791) (lf 8707709960891962720276) (lf 114912858267791) (lf 114912858267791)) (lf 16175194319) (lf 3375457)) (node (node (lf 1035927981531660455) (lf 1004411581171810364) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14295916693) (lf 1044936275599491120) (lf 14295916693) (lf 14295916693)) (lf 8121147479) (lf 95667980976156)))) (node (node (node (node (lf 1409359877) (lf 8855419025868775440412) (lf 1409359877) (lf 1409359877)) (node (lf 15637881001) (lf 1044957722250641476) (lf 15637881001) (lf 15637881001)) (node (lf 16577650887) (lf 990900775847247920) (lf 16577650887) (lf 16577650887)) (lf 13872528070710125199416)) (node (node (lf 702640716170477700) (lf 119860995244116) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1387172460931514418) (lf 828737101985349640) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 12987084341976450695200) (lf 8117513256112264724548) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1056863)) (node (node (lf 116558232961156) (lf 860288693293219852) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564859) (lf 990868890009862156) (lf 1564859) (lf 1564859)) (lf 136904835915945) (lf 3391789)) (node (node (lf 778263) (lf 105015306240048) (lf 778263) (lf 778263)) (node (lf 12396716473473078771728) (lf 882796790993518630) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 132507057856721) (lf 3482023))) (node (node (node (lf 2617319431) (lf 113261375242286) (lf 2617319431) (lf 2617319431)) (node (lf 4093992973) (lf 1044946171204460618) (lf 4093992973) (lf 4093992973)) (node (lf 51133398278219) (lf 1099005860212703280) (lf 51133398278219) (lf 51133398278219)) (lf 2056315)) (node (node (lf 13892706439) (lf 138555109113976) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651826838) (lf 7231970428395444469768) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925351) (lf 9003056064037875679324) (lf 1925351) (lf 1925351)) (lf 2023647)) (node (node (lf 1261038684136980500) (lf 1098955282677751820) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 126458200178887) (lf 8707709956493916209164) (lf 126458200178887) (lf 126458200178887)) (lf 15906726091) (lf 3260741)) (node (node (lf 8191210140627507527822) (lf 134153237332016) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12470512453668838203410) (lf 8707691958588081111082) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 16443662547) (lf 3441021))) (node (node (node (lf 2751602697) (lf 136351656640566) (lf 2751602697) (lf 2751602697)) (node (lf 131403384938639) (lf 1062977062656868447) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332555816989) (lf 8707755016679445807160) (lf 53332555816989) (lf 53332555816989)) (lf 70926889558125)) (node (node (lf 114909770817677) (lf 1004393985495842824) (lf 114909770817677) (lf 114909770817677)) (node (lf 33539064487979) (lf 8707754990291166740488) (lf 33539064487979) (lf 33539064487979)) (lf 15906676933) (lf 17249018081)) (node (node (lf 1286173) (lf 1004418175557320724) (lf 1286173) (lf 1286173)) (node (lf 1486237360290619402) (lf 936830091722620948) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 131957302051044) (lf 3277139)) (node (node (lf 15302197380) (lf 1004411580903374904) (lf 15302197380) (lf 15302197380)) (node (lf 46734814781461) (lf 846774590507466800) (lf 46734814781461) (lf 46734814781461)) (lf 136905641320661) (lf 113259361976336))) (node (node (node (lf 9597722763) (lf 123159127523406) (lf 9597722763) (lf 9597722763)) (node (lf 102816619585683) (lf 7305577260705321746440) (lf 102816619585683) (lf 102816619585683)) (node (lf 139103053717661) (lf 8560226102284798001212) (lf 139103053717661) (lf 139103053717661)) (lf 141304224719069)) (node (node (lf 12013723795) (lf 1004418174752014344) (lf 12013723795) (lf 12013723795)) (node (lf 499771) (lf 747674507178983436) (lf 499771) (lf 499771)) (lf 16040911047) (lf 3375385)) (node (node (lf 121508719763613) (lf 1004423674323501094) (lf 121508719763613) (lf 121508719763613)) (node (lf 131405532684431) (lf 7748515297854340235284) (lf 131405532684431) (lf 131405532684431)) (lf 16040911055) (lf 3490145)) (node (node (lf 1384489) (lf 1044940129527726140) (lf 1384489) (lf 1384489)) (node (lf 16443482325) (lf 891816085010481200) (lf 16443482325) (lf 16443482325)) (lf 16712130791) (lf 116558702215196)))) (node (node (node (node (lf 4630683653) (lf 1376296) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 1098986069003329604) (lf 1400875) (lf 1400875)) (node (lf 135804116066455) (lf 936859778536783920) (lf 135804116066455) (lf 135804116066455)) (lf 16712130793)) (node (node (lf 85771571798148) (lf 138552693194836) (lf 85771571798148) (lf 85771571798148)) (node (lf 93696104730989123407855638) (lf 936823494652854280) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17248821469) (lf 9003002007648207601732) (lf 17248821469) (lf 17248821469)) (lf 909407)) (node (node (lf 450583) (lf 882810539720867852) (lf 450583) (lf 450583)) (node (lf 1459221260487139332) (lf 6936804511016068513804) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 136905372803241) (lf 3375413)) (node (node (lf 1319063) (lf 122608163455024) (lf 1319063) (lf 1319063)) (node (lf 132506252353681) (lf 7674692302657953431590) (lf 132506252353681) (lf 132506252353681)) (lf 1153054011731837160) (lf 3309941))) (node (node (node (lf 10134560903) (lf 136351119769646) (lf 10134560903) (lf 10134560903)) (node (lf 7315365937) (lf 990906280049344592) (lf 7315365937) (lf 7315365937)) (node (lf 138003542139091) (lf 7305757431078695960632) (lf 138003542139091) (lf 138003542139091)) (lf 16980599027)) (node (node (lf 44531361882121) (lf 9150666044325327929434) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639543) (lf 8560136001704948105224) (lf 8120639543) (lf 8120639543)) (lf 1876069) (lf 9445859000902036996286)) (node (node (lf 1269787) (lf 1004396185324437524) (lf 1269787) (lf 1269787)) (node (lf 1035945575865442438) (lf 8560181039900245147660) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16846250187) (lf 3244363)) (node (node (lf 6509830173) (lf 1004406082942500914) (lf 6509830173) (lf 6509830173)) (node (lf 118211795902611) (lf 8560136020396645777450) (lf 118211795902611) (lf 118211795902611)) (lf 16846315731) (lf 3506559))) (node (node (node (lf 92918464454791) (lf 9150666024534118629430) (lf 92918464454791) (lf 92918464454791)) (node (lf 1071961176664227982) (lf 1099008064269221996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725987057693) (lf 8707854095871248138296) (lf 68725987057693) (lf 68725987057693)) (lf 68727329235005)) (node (node (lf 936828446616682632) (lf 860285394489851912) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 138001394393267) (lf 8117513223126915891208) (lf 138001394393267) (lf 138001394393267)) (lf 1876165) (lf 3219847)) (node (node (lf 51131384569869) (lf 1062972117538930708) (lf 51131384569869) (lf 51131384569869)) (node (lf 128657491869899) (lf 1062930883168043028) (lf 128657491869899) (lf 128657491869899)) (lf 1957999) (lf 3408215)) (node (node (lf 10847144912192706764806) (lf 1004423675531460664) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 64327672045589) (lf 1098976173398310960) (lf 64327672045589) (lf 64327672045589)) (lf 136905641205973) (lf 131951059927056))) (node (node (node (lf 11476787339) (lf 136353669906516) (lf 11476787339) (lf 11476787339)) (node (lf 133053122240658) (lf 9002677715489687502856) (lf 133053122240658) (lf 133053122240658)) (node (lf 1135030266232471708) (lf 9003056046445689634876) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304224522429)) (node (node (lf 14161436819) (lf 1044909887320743944) (lf 14161436819) (lf 14161436819)) (node (lf 499741) (lf 6936741460621285212172) (lf 499741) (lf 499741)) (lf 15503777959) (lf 3522841)) (node (node (lf 121508719730829) (lf 1099000915765919782) (lf 121508719730829) (lf 121508719730829)) (node (lf 8781650092566125265038) (lf 9002893894868871446548) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1974385) (lf 3195235)) (node (node (lf 31338833174537) (lf 891820491177246788) (lf 31338833174537) (lf 31338833174537)) (node (lf 16443416725) (lf 990895278289027120) (lf 16443416725) (lf 16443416725)) (lf 16577880247) (lf 136349911810076))))))
set_option maxRecDepth 524288 in
private def p24932 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e5c3ca47498f2e1d223acc7a70eb11c8e3d387228ec31e9c3b047838f6a1eca396c7b50e591c863da87208e2f1ed438b46e58f761b923b2c7bb0ec91d763dd875c8e8b1eec3a2472b8f761caa392c7bb0e491e063c7879c8ed31e3c3b4473f8f421cfa3a7c7af0e9d1c263d6870888071eb420147518f5a1d42350c7bf0d411dfe3de86a0895f1e0c257477d8f0212ba385c77f095d1c263be84ae8e0f1e14257419b8e12066a374c70b03351b96383819a80071ba400146e18dca000a36ec6e100051b6e36e800288071b6c00143118062100c19342d986220b62206c4870819103e243840e86d312241b444978906125a24ac483092935f61058d7c9b2b0c5c6ca4cf7891a33da6c1c20b1b0535d618b8d749a83170c6a04d0f8086343a67cc31b19f136d6016832499c713446714cef862e33ba66dc46f19b533ae0178cea99d300c4674425b8636096a130c31b04c10e062488380888f1234223437b89220dea1bcc49106f10dfe248837e85670c6415942b786320ada15cc31905710bce18b82f285db0c5c17642eb862e0baa210c48f08410ac618c82b0856b0c6415a444f891a113a225c48d089511262468448889b123422644a78916129a6d9c4d91a7136c626e8d429a170c646854daf805a1d0a203c031080d36b609b8dab8ee61bee3d386fa80c702b40314da98972179238ac7a70e291c9e3d387269b4f15c42cf4da587f2045227ec4fd09ea18d2194c4d70651368e2a785510979095e35f8257036d368602684ff067d367e05a80b1002136765ad8bff02b22c5a6cdc26b04da1f7a6ccc31b015a33e26bec0251afa12c40ea4c9787b2325a6cbc3e107b23262382c4cd0a4910ee0df877b02c21cc438243af828618f41d7843a9b2b1914176449b8906126a6c9c027064d364627a85249b1f15b42b584bc9b1b1dcc3d2c7a70f49206e16482c31035362e43e8883075e221a657cb8b193e0f5c6574d898d4a1ab43444d8798262d841eb8c2c9b0b150c25e42ef862e0bba6c1c0250082018a160c8250582215a6c0c0f5079135fe247848b085d35f602081f29af7123424783c29af313f427c86be9aef03d41e34d758c8a0bba691c6d11a451e1e01180688dd713cc19d45af89ea07ba275c0a304990a7627585af053a12bc0ef86eb0f0d0bc618b82f09ae70c5c32282f09ae305240c34d6f8a86021c1164d6d88ea0eaa6b5c6c30b9a199212fc31b04bd2cde26e81d895ff35ac5838aff046a2cda583ccbb04622c1a6b5cafb161a08e458d4863847a218a6b4c25b1acf15e42ba84bc9acb082415a81f48187030c54b80bf1615030e06080c314cd358e01781109ac3229c45a845511592e5e5cb8201181d357e18b85b50b720bca6aec01d1ab7132418f47398eda1ce256fc4df15bd356626e85e49aaf00ac0e84d5580560762573c68507ee179a56fc03303a92b2e56f8ae707aa2b2a6a9cd5307be0f4c5714d5395be0f645734d51896e12e43284d4f896612d43284cd789fe335a085c10b02c1353626684f51a610df6245839b015e0df26a5c567062a09a4051824a9a9302b40704d479a621b3c35f4d458922123c19f40e58396027a06fc0e50342037a6a1c02f03ad037605780dc9a8303fc1e5429f86260a7a69fc4d303a934f602380b9067d34ee2698d398056075269bc07d06c134d60a5814706c134ce247855d002205140db47198f761c62381c7b50e0534c63208d2f8c7e12f204fc0ad01c5026e04d8007013d34b603e83629a57190c237868e8f73124405c87b89a5301f41b247778ef21dda693c02919da0042692c3170c9a348e2b586be9a4317743464d1f8b8603fc13f418b8b6612f42fb85e8831306240ce818a9a3b0b04424422f810612dc1178d1b829a004268cc5710b45345e32286be9a2b1b443444d138eba1eec37b4d118d0e1562687c4b10675343606a80988f171e843c54d0b8c0a04bc15a4d0985b60a0239ec73d0f5a1cca311c4cb003e0f8418f46198c32188c35f4d07824217bc682c13b1a071854680c6fd0ef21ea267fc3ff022933f62b785a299f706840cf825f0d6a0ada67cc57104bd33de321844a8237134c0e941158236002408a406d80f60252035c06d000a01aa67ac52119e7187c31786be8b4f33b408845a18b421a9c2d34cf18a86021c1b14cef8c9a0bb2676c0f101de06da675c20903a11ee62bd837c84bb0c6c12e4693892215ec1c046918d221a8c34947918aba06da389c49106f91bae37587128f131a842c687b90f761e423abc7ad0e791b8e37187568dbf1b7c3c44ce987fa0c8a673c4df0649339639f87a10ea91c3e3d7870e880f136c203474389a20c92203c407064d096618d82588dcf1b9c3a14ce387fa0c9a386c7ad0e1933863ba86f38f2e1bca66fc1c70126060a2aec129025a00422acc55d0966156266ec12b024e004266dc6430296112a66cc5a3099a169266bc04d03e517b602f80610021179e2f684b50bcd2f0616382bd10ad218e120823317810bde17b886295632c9c05e8ab099ab161c2c28c6099a716e413f4cd1833e069c0c34ccf828e052c1b24ccd8986182c2e94ccb87b60f3c62e4cc9897209e40fa4cc781e60042662ccc50b0a16046004cc59806161c63e4cc19982330e1c883871125330645683930fd932fe0228049036d32f601683289977090c11f823915f5) (q (ReplayFast.packedGroup 6 0xd444964ed78016026204bc009001e025a76ac6870ab53b4e24e80e09da30c64767c63305a523be26688ee9d570c5c18c8eaa9d9b0cac1bf4e45862e0c647224df3804203546f94ecb886e0d62764c2651079243e0208e4e91fb16dc1e348e9921e0c6418d88fd11d13ace31485209d0f0fe408b48fd841a16ba477c5970a4123a675e890f11fa3a1c75988e91d0e3acc4774ec789623552477c34306a223ba514c1f5142700140ec49ff896e156a47eca131d6628a4743834511f923a64ff834b11d13a1e1058e869d8b12dc2a94ec39a0204da760c4d50d02178a75fc4bb0bc90b3e18c82ce9d7b137c75a4ebb8a5e1c2275cc00506493ade00483269d6b00cc192419b8912029c0cd4eb386320c6c758c4ff009a07d2757c00b012d3ab6021833c9d4f136c1904e9b893a10b26f8c4db080232f2671c4d11d2125f624e843492f700c4671496d873a038a4b3c31706363a624b2c033064524ee18b831b1be1243e753893b12ce3a9c4b6897d121e1acc18b86ab1aaa0c1c26e817f0d11243e4b2896d12f60904487497d862e0c224b6c31712fa0c2449d896792da0c5c18c896692fb24ec18b83191d3625b44b3c295051225f44b38eab8b7209f274dcea9062e068c0d586871d353aa626c8d549d4f3a944be8319062e39144b38ea71d520c5c1834ea99d4a0c6418b8e4512ce00bc35986ab03b21364754817d0d120c22754c97d1d4f0a2c4b64ea5805e2cda751c49d08fd3a8600781169d3f0f341904e9d899e17a274dc183060d3a6603d82269d2f104474ac4f306793a4e2d880ed07693a3607a81169b27136c1fd8d92859f3a341674e91804e0c92747c68306113a3635583190d720b3431a4e8b804a13740eb4e89862e0c6413e827b096a00240eb4e8786320c6c02081ec878312e419d83c108413a1636a851f0b3d37e62e08df89d071b640e5839f094d3a062ec85e11acd39fe35286b50b3d39f62f78121081d39ee0aa864f089539e605480ab002139de30182b8881b04842f7840c8ef730641a28c0e8e53126c73b87290ef5349e03d8d268c1f17c4161860e81fb0b0c07e4e778586047c150c5f1054139d6097842081fb047c73840f981fa03e40db4e73800e002c0344e718d9637a60e18de89cdf0014005809c9cdb0c5c0a481b69cd711a42534e6982920bc2706c0591c190ab666482ac9ccf07841304e658af602e41bf4e3d824a38f2731c17119d9398603d8e5f8a7208aa72ec22b00fe01ec0704e5b8b7212f2704c3051c1139661c888b29caf05246ba4e0b8b7217a231ec475039235c2085c14108b2042a294c63d0e35149e29384b10a51377e19e8380962f2d6c0bc8b16819307146ef80c8837b06f408280591c1604f272ac03703bd352e2bd8d4a9ca7016409d4e518a8208b2727c02300c9393612c822319b9392e3df80649c9309dc6cf47498e921dd2723c145021a060a722c0f304f5211605280a31089390e1e584089c83367c12f4d4b8172097a38dc2211a961c6c16c4e3f832a032271ec5f3053d38ee3dc8d6f1ad137be00681108e8f37bc3a34e3983521c4a396c6a50d4e38ca38dc72d0e3538de01480949c6b06a4226470b8dbe1c2a718c1e104b6096435a8e309c67078412f8e31835e0ada6b4c0b91ad138be02881db0a060872716cced022d37ee18b8dfa9c57008c3df80109c5306a40714e27804e0c8a712c14b08d2061a711c0f3022d388625984bb0bd1387e26e81d29c3b07440e980071c3712cc1154e19804a385e26c81d89ba71b4c6e94e15828a051c2f64e13812634ca708c145028e0042707c42107d210d2706c11f02750ab6156827e9a47143402d8d229c1737840644e09829235ca703c145021a0612702c49b1b5604f2701c6a50d5a1a3a700c6d30c8a1a3a6ffc0f507de045a6fec5fd0d7d37ee32482ef1bf316f435f424b8ad2092a6fbc02f03b137d637387069be7010c0324df18a7208a23bfc77f1bdf1d842074ded80b203226f5c1c500b237a624d8dab0275379e15b8bc09bcb00b41914de384b2097c2ba822c9bc31bec3784ddf99c2126a6eeccdd056d376e05383689bb30cb42f98125081d1c063b287009baf13d40f84dd589ae0c826e9c1c908ea129a6ddcdbb0269374626c81d29b9f052c2264dcd87b2323a6dcc4ff0679162e6dc858a9b970554327844c9b9302b412e4dc7804a075a6e2c0ad1b6d370e26785249b8301f404e4dbf8c8611326dec0251a7d36ee38186f89b731ddc24d40678f7e019a3bbc7770f311ef63de80c89b6f15c412e4d698af60972126c5690499359626883209a4703243de858c9a431b8c39b4cfb99c20322583c7390e0d206e5f88ba104762c2a3dfc03d007e06da3dec6f50f351eee2b7859c8f6b029406447b38ade16923d7c02503a11eb61ea8b508f4f2994552823b150d1e8658c8c3504762eaa3cec57104b51e5e07f85c30501095e18d82568f2b35940f8478f863635a23bcc23d160d0ebe24283ae8edb190469144eb862a13aa160c81b05811d6e0d18cfa8e631b3c690424b862a092a24cc48309310a8618982a0849b0c54126424f862a093a21ec48508791ba639886e88e531cc439446ff8e621bfa37ac7310de9066e3bc819a8e971de43ad472f8ef21d2a37ec7790df9000e39780028e3b1cbc38e46ed8e5e1bb2370c76d0dc11dae3b6876a8f0b) (ReplayFast.packedGroup 6 0x6940d68183063a257c21c868309aa0f3418683ed12ae004c4a282db127e08cc4a14013886e16c43aa873f1d9612a40ec801300660c7c4a743eb87d610e64a5823d12850fae04581a5035a060c4a989590d061d443ab83cd061a0fb44ab84371d9616c4298894505b624fa18ec48f091a0c744ab85b707960ca60048b36863b14b41e68ecb0eae1ccc6ae894f00a7136c75a401581e60a02001c003002a3a944ae401587d60c7450b83291262007400c83cd000610e452883ed148e03a421e831f0e661cec3ab87510dda0edc02984ad13223b2c00a443d8032000c1f5832908720fb452380e914a20c7450b8931079a12a425584c9076e29643aa873f1d963bec51c443980320fdc0014403842a371a037c4dd080d014e194893100de0c7450b801d0006056c074808f080608ec0298a5912021354203c02503b10fae19489310032000c1f683f7148e294421b8a391e7a3bec78b43298032000c246849107da0fdc5238a5107d63c9c19443eb800600641ff895d0916123c219862d13c604cc4808021063a285c248833900ca28b406a834114850ca6001801907fe2574245848f086618b44f1813312020ca40d886b7091a12440218041145a0adc19682bd10b10ca624684911e4a000c00c83f714a20fb4523848f091a10dc450431d80320fec00142739be2122c0d281ad091a101c78340558d0a11e200acf3d1471000e0018a17002a09cc528801907d6291c05d8a43091a124469b8a39086e0152139c02d07ea0ca475b40bb8d761aa4245849107463c4c1d04055891a1244448848b070a229200ac003142e00547a58a2d1262122c24781a5035a1234248842d07ea0fac1fe8a51148e25740c1815b00aa28e421b880f065a205202ac48d09220d7c2598e90802b000c50b801514723ccc1fa8a51126206940d683fd12ba060c0ad848f0922200c4038f21065a28b200ac931120200540018a1700e6297403880bb14a200641f583fd148e25742d5843701d20edc02a86e30db902ee0018a170916123c1fa842c80e70f3400cc48b091e10b2001ca5d00060f3479c40038006007400c8931120201cc4f182151aad01ce354848b091e1adc15d86350865000e52e84cb063a0c7c39d87370e3a1e0445c8f37075a16ac4e5810301d23c642e98293020a0a544f1807300061aec0da86c50cae296475484d91ba224c40ec81f7042a0824003890112f226cc12f80bd1e2a09ca039ca5d0916294420484550cb620447988a5880070c7c3998751076a1cec22889f90c72194c09086ed1196122c240848d08fa05fc49880030386125c039877108721e0c51c866704763cf44c8400389161244449832d145a3c840018071147101ce0e184970ee61dbc37d87650dca04ec21e80730176023a78cca5d1e6e16ac265831f0e661d444e580e9076a040c1d6831d091618242f78d7f0812114414985cd020a22c40e186cb092e3a1e6c68614916322c423b88089397257479b88b91396294421b8f191471272e52e8da502fa27e414589cb01e600bc7434f3794ba123c2468f3691732974247848d11723cde5238d4113963d3c79b48b994ba132c18f87370f021ccc3a885ab07620edc074895d1ea229447ab88b90ba618247aa4f578d521adc15d86351eab0fe46bf48b994a22574245848d1eaa0fe445c4f558242070c3638dad092d3d4652e84cb063e1cdc3c085ab1ea23d5452c4d078592341a7aac4cb063e1ccc3a885ab076e03a477e895c9ea7001419c4f518996122c247865b1dfe174a7a7c3ef1e19000e2478491067200d40014f4d8086351279cc3e107aa3ce44ae4eb78d621aa4245848d08f211ec0bf868a9af70fac246848f078a35ec25a8eb69e97123c2488ef693ff12c44ff4f4989ae36d279fc3f71e7d0c4626b83109e8f135c7a2c3f506413d0e25c827e9e83002c3ca4f3f8916123423c4f3d891a1244043854306cd3cee2dc82809e733c345234f37851a257279ac3f70d153cce246849106c20d7c00384b3064d3cc60d281ad1e5f3bf4796cea903053cae26e8d549e530b6c1844f27886e3c9669b8a389e47123c2468d409e43123c2468491066e0ce425b800b06cd3c7e16d83069e3b0ae41684f1b8916123c2194f19891a124469b8cf11df624c478bc99104762962125c0a704953c5672f824913213c4e2cf81b5034a135c7488db501b51dde3bb858c9e230ce419b800509620c92787c0f50795249e49389309e1b123c2468f049e1703cc6b14f098b6e35ea783c18108f53c1607a83c49e0713646e34f018916123c77fc60908653bf626c8df69df712342488ef98a6e0d7a77bc0430671249e24784910686249c1a883390086234a6dcc04d1b71345e3688d169deb129406c83a89d9701c47654ef38d6a1672778c437112d3bbe29c855a9ddb14e42ab4eeb8c0212f2774c53706c53b9e2a183649dcb12741d04ee3886a17e42164ee1854607ca76fc70f0db53b76151827e9db7181473a463d860a18f276cc02902323a3e007809c9d130c5c7474ae7801e0262350c62d15cd16c607685b1076d066e0cd86a09c8b259c4c249358c5a17a2496c62d0bcd245e6d28688921710dc1db48d1862e0c64755827d096a23446aa893491a3391418c831704fa12d446882931aaa242a468c317063209f425a8e8911a2355448f48d19aaa245c10a821711a2))) (q (q (ReplayFast.packedGroup 6 0x364243bc4ef09e21afa236c46d10ed0a7e2f8829e9157134c10e489380f601dc12e48778776052c22548598d6a1abc2e28d8e908f012c19c43c1834e067c0c14129801a04a41e048158a66133425e4811843601aa407c4f706751fae02381b68f47203c3d187ea901f0e4c1c287e49007200c3f6c39307221fb2401c7eb072a22b20f3c1e7056d1e8e1c488768f17071c05581b68f030f6c1f08b888eff1e8c3bf878b06961e023bfc7a30efe2b1c1a38acc8f471e8c4014807842a01aa3d1c78b0f461e02401c77f15891e8e3c5835319051e063c08c908f170d3c1a8834519491e061a9834919111dfe3bf8adb06862b4a3bfc34d06822b523b2c2191b790b3e6d88d4309a60b3a3abcdf905011d0624880af036d1cf627f8d308e770fb473a4735820a04243fb471d8a86021c23783648e173aa42d046ed8ae612f236fc07b04591b7635386af0d11199e0e5839f01c119660df81608caf08246e844e381d2242a05dc01909c602ec13a870b069623b232ac75d0f45138e1a18274817709d4271827501760d1c4ba40bb8a0602ea271c34312dd0ec626e893484eb09d432b850301d6138c26f81330caa0ec4376401987f60062271c4e304ea0d4432b44e5860a1a32271c48f0922138a13acf4b04e910f60bc8e3684eb25c413a84b10416371a13ac5031e9a25c413a86590dba1954075870b052610f213acf4d12e201040d886b704ea139415a820b03e513967a686de89c3140c27084e909ce139432b8f4d0cce03aa36ecf4d0db9199e27484e709ca195c27089710416371c38584b5087a0a4c14a828d0caa199c32c470b84163a2a383c00d04fd199e35d81b512e227bc151827f04fa003416d825d03e9196624784910ccd139632c835109c9196627384e90cb21954383805308791c1e281829301d51966270865909ce13a4376c97104122b7a373c62d1e351b7e4b882150953009425446dd92e2083c0208ee08ccf27146d089688cbb137c6da4659891e124419b4657891e12444798da111ad1956247849113ae36844b545d3897612d42ad451180f608aa256c3cf1de110e6493892281d7004c0754123891612341fc847a8027048c009817b0916123423d83f902450c4635d86a9091612442cf83a08027048c009831112190fce0be811486230c4449983f31252000c35d86a9091e12341fc89150b3e160c6c54311924e0c44491430d89823aea091c6b10d521444091830d1d4a1a22186c1230a22004c1868ea5095a24e45308a550cc210e44fe44ad895a196c32f8933087227ea256c92b14a619744fa843982f20c3a18ec27f05e50c3609185110d761aa42cf802f00061adc59b830d0c6a0c744dc843913350c7618e858314c2279421cc60b111d0c7618e848b091a358218eca53135e29544ef85830c16230a186c02f19d637dc0e884b3096a137c10a831d061a10e4508430d836a1aec12f848b091a12441af830d095a174c51d8437149112b64608267108d0c3624689a7095a26aa091c5110026000c35886a9091e1234248890d0246257c4ac84c10caa258c344865b1a6e254c29688ab086e255c6a089450b5a1df43c5830c8cab004c795890c8ba7160c6b0451180263bf4754890c895b10dc455408f8e161442009c0131df6023c25680131e7a08ec49f43f187e23c22256c08f002612b479e823b13123cf400183431e42262a2d8c65b0ba5023e0018013011e257a256c3fd1e65023e7908a2f0686023c50e44ab81e60442009c01301d60fe400c44618d0e11f2200c53904590fce1f98f0c81d703ac200894f0686000a200c0bb08c109ce245848d08020154139446180060d1c4aa40eb81d63af44a743b1891e124475c833881d703ac4a8430d8a9a160c4a140eb8762000a009c003002625644a980eb129e0c344a883b19e960d4446a430d8686253a091c48f092213a4273893d1b422542075c48f091a12446bd8957086e03ac4a888a1065a2242075c48f09223c42009c013011f0ff400c4013861a004c0018f4f0956131400e808f01d628d451e83cf0b560c7c3998709091e124427484e712e6368451140eb80061314091835101d5048e00e83cf1d961cf418f40eb80063d3c075408f9e9e023c51a852d1dfa2922075c8f71e960d0c512408f8026023c51e830d0956000c256801d098a0f3c18f87370f02122c2478eff0ba6196c77e8a3a811f004c296808f1dfa2982073c38d014a0322047c4ad00260c3425583cf003a000c262831f0e661d4421b83b701d60ec409180e70eae01c41ab852d0e6e1da43c0873b0dda12042d880231e02174c32c811102ae023c230838d014a071424d876f0dca3bf446745b180260c3425580030a5a0d4477e89048957122c2478a071dfe12aa272c48f092213a427384e392de368450144ab94423d3c506800300e2130c1e884370b56231c24085b107620edc09184ab1d961d0437387810e0e174c27184e509ce195432c877e8b631d5439f8359095714b477e8a1c89530104034443d891e12444bf8da114650c76247848d1e1d0c3600980190006295418e83fd1422130c1e6831f0e6a1b7c78d8609061a10e61a888fa861b2844011830d091612441a68a41074215fc28883eb83ee074218ec01d07fa2842186c48f092213a427389771b42289a009c01907fe25644a9831d12be0fac39989590116) (ReplayFast.packedGroup 6 0x8140fd8b9a95d72094136888a95132b6c11a8bb515120d445d94adb98c22ad41a88c4e946b28d4070421f9472087a56cc6bd0d7615ec3e58ef50f7d2a1603c8a8494a701f404c429f853e366c13787c4947b02c404c4a39842a1eba516c26710691be637c826704da2062511c04d03e1285e43c83851111275e2f88d03125522360588a22907b1abc3538a2c8e9307242508a5c871b222443c888b038a02941c686cb06d21d2424d47cb8352294c12c478195b22bac1a18ad08ebf012c20c833c85bb0b7414047278e4e06bc72647278d7a1aec35a81b71c920ae210fc21f10e11c86179868902fe0c1a14cc1c305311c5e76487de853317c408f86cb05311be6411826310790a7e4eb8d9b0f950a6624d87730df61c9c3d2829f026e0a3430842458af60e8210fc21f011e2b6c133826f0faa20d40e782090d6a285a10fcadb039e082426984dd09be0aec16584b1011e0bd413782670ebe12cc35e86bb16de28e40e58429073612744fc857d0116033c51e8a5512be06dc10f811d10d2042412286f902720a642c1888c85332dec3c08b8e848b1c5c39082450532160c3c08b7a96df12cc2588b6f0afa20ec41783910d9a070c08f849b0ee61bec09b81050fde071c4fc817f0dba209a5b7c57b12be2dbc18382230742027406f4b6f815a15ec57cc1c715bb0e84071475f8f9e1f442bd811f0fae2b7421384290fb60cdc3ec832d0be61dfc084840f093a1d7c36e87210fc6174414c4add8fae0e1c3ee83a90d9a070c24d877f0ee60cdc37d8425026e04243ec4adb84da099c1378d570f8a20644fc80df0af62b560e583a095a71b2c563c1c309352b160938280950b05a404a4a71893a1a2252ec6dd061d29666768e2a94ab01e40b4809c9323001c4c84a39839612cc25880e51471294e17080831bc52946170822c93f71b2c4fd4a498d7a1aec13f827d05ba03dc0db4a2380f6096250bca171445291e6d6849a94870cb42074a41868a329a51ec6bd0d7605e42d349f993f228ee0d780da9473038c51ac0af0af928be1a58351191528b623886888f0b10a41d442578d5e1a9c0f0825304ae1a240bf83070f0a0272512c57b074d1e1600780790639095e12986af0d761a9c35a8309061e05240b9878504ad288e4af80ad01b60b440cf81c71e3e0ae250bc4b30d76257c05686df00f602740b98e6d140f3374168488d86a22df2413c4b509661af43578309061e05240b98741012208ac3c2c97505e516160bf809a840703e41e5408f811e080c3c28235047e090435384b30d5e1ad426e84d30d1618d463f8b35177e01ec1158253111a08fc1208b350b0a09bc2a5882718ee1f8c06a88aa93f73a1c24d49f9896612c435e898b01b61d04056857c93eb18b421a49e38be218524efc0430dd5275e1358822904f152c136882692bb15ec772478589be134c3c28215039e08fc6358abf047e08d45df8241166a25744bcc34f18ed25c62a5887492bb12cc4bc86de8f0b134c120823f1aae2cd2101c08f040613743c284d319720a446304785811e080c4ae878492bf02b412c495d8d5e1a9c34584b309a608540e7823d046225745a28bd104de01ec36f822b04aa0c043f182ff1002071c4bc80e2927f09b440f4785811e24fc10145898eea1e142c449598c66149a49fc4d312aa32e414a8b8c8407134c63e408f89ba080c04786af0d4e1a2c28186b50d4e18d42c1893f128b0b1c445493f8a061ad43538635047e160c622888d911a1734445420389ba023c28186b50d4e18d4357868b040625741808509111d22d61488bd28407140c35a86a70c6a12d43578c811886182c1018825039e0a1c1498c3b16de03cc00a827f03ce00440a882f10446222c2e4c267107d023e49f81f712b2137c26e8209042a073c2e486af0d4e1a2c11f824112be023c4bc89448b9308d411f8241096617244af86df06a22a2a2e4cbb90dbe2cba047c23f0b0612fc45a8549069a31bc5ce85c90b9a13a4047495989ba24fc35786a70d16137c10a81cf13be25c44bc8959047a275a4b8c4df12e225742c38c9306a22b724efc21509be12cc4b8823d046226cc36f89d7967a272e1a88a7093672f241a88a92935f01ec04c4991801601924c5c19d0352036a4bcc4b509661abc35d897300f608ac04e809904aa052406b82ef1cda25de152897581ee09fa4b9c2f11cd2054404e497189be25624abc1c7030124fe49f858710e124fe4ab823f12ae160c1208235105607f4102893f173e2a1457c8b91004a01ec686493f927e355c57f496f86862cc24abc6af0d4e1374345895712de09b44ae496f8602209a4b5c1211bd1255e63c84df18da0d441a18957158125a6021833a92bf2cbc1a88a6892bb0c04446495998da0d44560495798ea0db4687493f896612c449f4955805e07424a9c1c701b5251626f821518ce0d4455d49439666090463c493f84a607c4005822a926b24d411f8231179d24d663c8235177924ce0e18e04926314ec1b245b1898e16c2156c049055924ae0e08e0c92530e4c6f5481589de2052271c3d309c5249e18b8d16922b007418f48b9842622e20f3c12b03cd1cee302873a921b0724735490b83923892009c103002524062468cda91af06740d480e0919f0c24465c30f02920bca463cde3044d046667681189187008c08b478780861e1a45cc4cf0c52)) (q (ReplayFast.packedGroup 6 0x1d6e35a81e71a1604bc40786170841125604781d2865f13bc291419388ba041c0e08059072612543ad877103260cba538c6af0d4e16445384c93880e08725a0c4b9097615f232ac6551681324608f85f1179d04ae15a82b3025607c24f1c6c7020a278a645c1af01c532260d780e098c304bc15c86171db60cec4b4804701c518460e18b9f1b1a1b2c30841198396046401480610e4d1e4635e86bb01b6024c0b480910f21311635786a708ee2dbe2ec868893c7117c09b47038052044224bc5330aa9058629e8510826f06ec24b87730ee21bec3818161026d093e1278496907b13bc29048198a66155a376c5770dd91e0e0e08b6e8eb7117408384950eb336ac09a4723825e1c8c76d41198d7a1aec08c47478af61ad46b381290bd91ca6740883c8e47170c15c46e580c2076234cc4330d2b0784331812f12d20ae430b8eda8cc702b40f08d5503b2036c003819f1bc609e415c463983c20b2c10e46178b8612f2309c1e10eb5184639480fd1c5e278a2f9c16b01390ef61de8434827b04242e7813c8a93185c34a861287cb023c2ab431597661682127c7730ee21e943c186110d3235aa047cc45011e15bc35786a7049e1544648851b0b420e0c1cf83e50a921784344886f08a2070c24a81c3090611dc235876f0e8a0c542af86b510ce21b43f980a71bb60504195832d0dca21ac08e84251c1d15260478c45049e1544648851b0b420e7c437808f049e154435786a7188a324428d85a1073e1524344845103860e0c35a8869086a18d415d82cb0212206408f88488a93176c21a44bf860a1a2a1f3c07f04550f96630808e849f093c43a432f8e061962092c0a7024a17ca127c08f0ae2093c28d874683371b0c18a88670fe621b443581bb090a18e40a081210bde066a127c08f188a093c1cf8c88849f093c0478c8b19210a76131881e849f0e0c127886f011e15bc63081c30d8e157c43380a709361dcc3b787590e8a0da4195832d10d61094434845b021217441f383e5057a0eb476d8848849f21bc0e186c7192207dc04783830ade15c425f855f106a21cc433849b014e1dcc3b787710e461e9438c87450f060da41978301058e17343318611046a152414b829d049d198e2e686629923023c2b887479922207a2f9c32d0be61d1a648c2631069320e2198c830869322e28d8c8898a7316462983431891322626c85a099070eec76d4c618ae220d262dc5e11079311662287d487cf070c363849b0ee61d64084845b0ba224cc1a283e6988b023c2b88265106930ee2378dce96df01645b74bd3820a2f3e7618610976b0b6c1144bb38ade0e8a5cfc6cb093520666d684948f9f20645cf82630f9d2e7e3e2881984d6099440c4b9d825e0ae2409c1050212204a21dc43b0931198e33186990c212df637d81348b130e442c447478e8e0da25b7c1211682344c09d4b4182420cb42f7840e8e53070c3944b2d8d9a126a581c46708992ba60ca8368811f136404747fd85fe1ff22c4c5090b112b6667681308b131b342c4849a95ab02bc03c807d0e821d7c1bd4ac5827634043084a89825e0ada52cca6316060d2c5824a4187f20fca51ac00d00c926ce5a28b3d06862d024aecae9148232824a2c6af0d4e2226182868e907726cc5e8482f838a126c67080c4905705fc36e474998922abc1a28c5285bb03ec16e472781b62b5406f4721865a1424653418d927e20aa09ec6170f521bf409cc13d031a04e20b0c19302c11be621481148b93368469e825884af0cec05a8258843f288c026857b101d023e37c8257043e023c39086a70d6a13742698025041618d43a48a350b922f044a287cb0e4d172606880d907061ad4353863500a212cc2588b6f12ba15f4114839b05b60acc44482670b9220bc07e883a92bb2dbc3e5895d0d7a1aec36e830f0612060c1118a58946b1ad43538635146a067c6f38a88946b12cc2588d4914692a265be8870949310d421983e908411d2626986b50d4e137431a820b004a1c5c3e5872714921d2456c80648e4f12d435a875b056e1c9c56282b28e931af435d8a891c961c5c2bd874919812a26592824118b5292642f826f13f20afc3e847218df2095c10f8721011d1f6613787d893f309bc3f04721804212cc25884dd09a6082c4fc805f01aa03340698a890afa1c840b48079060e209e0a685ec8e4312c435e86bb036e1c840978cdd067a01f41bd47218966144425a86af0d4e209c524872095130334069802101aa1ad435386350d7a1aec3e5895f036e01ec2ae86a7086610c4253883d147b05fc18749f984161c5c0108a3d004226bc12c46f98f5e095e10f808f04ae1be23e9c2c7057a1f4a37cca890df2134c45584b309621af435386b509ba18d459689f9033e071c1838b9d128a2dbc16d8f4104552e760f0825317822dba596c71703c2094c596885f16dd2e6e15f885496df2dbc5958233176d2226444888b17230a6442a4b2d8e2e15ec13787d10fc20afc59685cd0b9e1f8c3ec883d074d2cb6596824118c51be6544829f13f2072c12286f896df090411a8afc9513037c14f88ab09be134c5b7485f858e0af442f4257843e023c6ab84d30d6a1a9c26e86350056137c45584b50966095c2888a89128b251416385c896fb335462d858318b12dbe3bf804d101e15ec38bc717150709bc3ea41fd96de2acc0fe8a8296df) (ReplayFast.packedGroup 6 0x1dee3bd8aa3153a0d0c54d477b8ef60d2c1a88c068f6315cc69487b0955f3124557835118b131e623884a69577143c28688b292f325e455f8ab7069a2aea4bcc97906a60d44633497992f231aa4b5c25305b1170e2e1896a98c30d1460a4c5b97c62f941a28a969807304460d834515492e6e6018b9b181e0d0460c4c03981230541a18c2497472e8c11d8c02975b08dc65d8bac8eef1b343bb47918f2221c2425c2c310953116629834d068e311a390c1c30e410bee17d8860979b2cb42848776977b14242c64b8397060f545bc46598282115c32c4b9f884210ca3d6c7ad16b12e6e1a3834d180d2cfe1a28b3e97232ee4545834f1779162e366858a971b11341e54b71886a0efc2194b6f87ea25925a1c46b0d112c9659280bd155d2be63cb8eda807700ec0ef4af388e21a32575c4691b9d210e05280a3108520fe2388c5b107e363a574cc95093a327a56ec1bb0f812a0e0e28b9e948f16e41fb85e8947704844424a17812e1c0a4b5c0ff079124fe2338688912b0b1c3f0488d8712219a43cc02100c9218e0ce84a6809f0ccc027482f8d9601641c98929032a20ba41cc7db107209a44414859800a3aba41fc6af0d4e2dba413c151104d1ffe0e580af073603823f1c2150fc51fee15a820f05711f8e10582b68fbf083c78e47b788ae21b22c1cc790b0631da3d8c0af06f51e461c8886e8f07133c41e477189a220f23adc00f05011d1e27b83368e57067c51d457d896215f2394c2c710e51c8e0cf8c8a8e4306ec3fd469981e639e234accc3142d15f6259857c84cf1af435786bb0d4e099a31dc53b06c5183e05783a08be716e46ac458980f201dc0db4547808e0cea207c5ef065a2ba420743bd80f217ca16cc53d04550a7604181b684cf35e40fa426382c602720cdc19d1c5104a629d8d2c80db01b4133887080db21cc094819b00da098c14e808f05b216446228d8e84c70ef40cd806d0a8e10d2036c63b033616240948263103e164c2c883bd0ad601b404786af0d4e07646aa8005000e01846c7898b0456176434583070c1e0bca332c2d1043918ee094826305b2207a1c2c86f070a219a2c4c129053a0ef416c839f08691196003822a85b3023c1de81d91aaa018406f419b877a0b64047812903361fcc0e3856b0ada01b43578465053a16242c886630c7608a40a48d7103060b6c1ff83ef10b118ee31d8ca68cc7023c6aa463b86120524179863b0c2e198c6fb81828b130ef40e3806d0ad6397416c85890ada15bc04786af0d6a156c2d08665058e2edc21982d104223182332c30902920bcc30b863b0b96198e0bc8db5081118ee6af85e488cb0ef416c812904c6066c3f9806d08ca207c2c9856b011e156c1de81c700da355431d822902920fe433182db0301198e1fb83e910b118ee65383bd00da023c357816d06120bcc0ec800500c2363c307ccc9043a09e416844658ad6023c2ad81c71cba168430788631aaa2bfa16cc8750ad604a41de806d011e1abc353843503960e7c7418e5d08a21194486855b0b42183c734886104420b6414e460f82fe172e3b280de88cb0c0433142d985fa15ac2ad85a10a0610c42e6863b0d8615ac2b6856f0cca1edc3d887a50e56152430782d90576050c3ad8850833704a41de85cb1d061a54232842310ea055c2b7855f03351a560ab82ff0d2a22040838881061e179c08a85cf16e11a5617f81570cc70c3c2f38735022a17345b84245858609122e5c86f10ea0bfc16389e28b1311cc741454788ea3a0a24dc19f19110ef60368265906a09943ea438d907e09943f0424f8b9a1b2c127426784ce04a60368834823314f4114406d8ae221c42b8808f077a01b440c872910e6023c2b883bd150601b440c883d039602b42bc857b0d5e1a9c35a8d670232374c23a868f0dba10c42db81290f22230c4b480d50782108208cc57b0ae2023c40c893f015a0464434849b0b061fcc083838c89371fcc0838509171901b6036886e892b023c40c43bd80da15c4047849710de0ef443a8571107a152c43985790af6108c19b88670e4221aa1dec87510e6023c036886f0ae2125c2a5883d064215ec43488670b96359c28483871972328465585b7093a32c41e78cb4848b1b0c122438d811e2e341208d5515e509160dd81070b963242036c57100da222c2b8857b00da39640e1808f107a124c2bc86b50d9a12544fc887b1ace02b424d87730ec20e3442b8dd9110a151c15d858912d21d1c1de819f048a0384105888c8b1315ec35a80ad0ae208740f1880f077a067c56e43bd877a10822a3c5710af639640e186cd071a215c08f80ad092637a4523805115f204143ff438d8ae215ec72c883d0aea15e435a838d0cc61a5415d805112d6221224ac57115d501b62b8857b0a8e01b424a8385112912562b88b9b172101b624a806d011e124c2ba85790af61ad434c8d668a8f0b1c122808f00da24fc1c88571107a15d42bc857b0d6a359c2a3850905a231622a3c4930d310e360f086e5043909162498571048901b60e1808f0ae220f4249857b0abe1ad466083a90ee201b414f8493058e0a6442a87df10f207843c1838d11060cac391406d8926157c13785090b12151c2a58241046a10d43f18b43179a3114015806c976f335411f8231176d33565d882351885329e4318afe8c230b0c3084ca5811e07623b8c08f1acd)))) (q (q (ReplayFast.packedGroup 6 0x286c32885811cda22fc40b885d048a23020b3c38306fe105c03a80690902059c4648a15089e1afa0b3c38306fe105c1aa83cd00ea02fc0348481069e0ee435f844f148a044e47f83d7079e256c52780230942287c67681670225113e29f84cf09790ee60d188cd094e133c2908ec119f90d561e68435017f12142418ce680eb01a42428481090616e403a80bf0c5a109c3148d0b10b60af446289e11c0a0d1c1b889d4817f02fc076c485115102fe34b819703221a7403485c702120b1c5e7407587061ee4389856f079a01a425a8d0301da16a42428483017e22ec21388bf069a141c282807507720d5450243b9896a0c821aac52d1bea0d5203ac069096a340c0768353069a01d448140ed80d216dc2dc85a9089d01d603485b70b7216a41a680ed138201b403a40bf80d216dc2dc85a9089e16041a6858706a6240c07689c100eb01d405f40ed896a3a7a05fc485090e2814505892101da0ee467280be80eb121424387551e922814505898701da0ee467280749207286c6c989028eab39844da444f890a121c51b89c9148a03b41dc87550e7e0d5403a80bf14ae263c730892e86b713541ad414f829e00421b9c1a906e6113a4ebc2c313ad1fa63f48395114d22467478489090a0e5444880af0fd13a3e24288a69d0f3a4406f48a5890a229271cc37906f61ad40d784209c6b0de41bd86af1c692c0e22384490d5e38e22e8c6d30ba122862428863890e22822e8c46710c62c0a2e7c5cf0ba222da323c6470c9612f2741c56f0e2501a67358e750846109c43480690b9e21ca73ac48310dd39ae243886a945728ac1a08a149acb02bc1bf4d05890e120c4514ce7884e229252dc08506c9292e163869d0322065c34b8d0494631ad41b88420943f10641b981b692c30d3c47f493789e217f425e4907890a120c4524095805602523c3c0b700210d6e29b84bc80eb122424280750a620d6a3a9c5fd1dd51d3e25b8556817f122424280be87670094032439782f636921abc07700fa1c4a1aac489090a14b41aa40bf80e20d5a034c0bf143e0d3c1a68341120e296c51880430432009403440bf8f0e2584013890706a60d2452d8a3109a213cc1928005005a0cf449b8411017e292c1cb83b3079a35921cbc4d10912120c3a9874f072e15fc29084251ac9009e0138ce68767121424380e907651e1e3c38a1f00621e1c1fe8a1e8f771b643dd47879cd6241c1a6834114b628c410c87869cd70d4c1a78a5b12f6287a1acc52d06b1126636684989b5717542ed86ec9a0f0c642fd86be99b3070402b8d0681cb1b646e2839f1b56346466c80e511261ddc7774e5d810e3b9a72cc39d015a33e4729c04d1ca5395e28c8513097932fe2fc863495cf00245734bc7997e07d25e2cf4919d2060a546cbc5178e0d2c5464e5389fe0cea728c2e31ca138a62b88cf91c52096a726c4b709661492725cdf904f939262df85bb0d7d38de44f85cd113938be26b83249c5702c412e4e29816208b2712c6eb09e6151c0268cf89c1f085c08d4e0d89ea07ca702c5b50b661afa6f8c4dd0bd537ae32282f29bc704340878d9e849b1b5468c40a7814e093230ac58d0d3618526edc4cd0a4137662fb85f50979373e36a8da30bea175431a4dc7875638ea6dec3990ade1b642d24db58382394a6d8c6cf0d1136b634381829b5702b43334b678ace028c5b34da1866e1d1c659c4fb0d7d2ef643b8520971f3a9477e86888f3336e412f857b0e8d1cbe1e783db196501060088d9f0082097a2c6c6c91779103e2b286c90a1216343c987990ec21cbc207487d99560bda3ecc7d910f927e65c78ca2911727e44454d9b8972151a655ccab181a30cc1f08b5a9b1b0f746054d8b89623b126c3cc0d18560f5c5ad403180620c8a6bdc53f06bd35c629a85549ad711dc3484d618d5e1a8c2cf4d5f8d5e1a8c689859e979b1b241c88bcc9a7b33145fd4d238d5e1a8c2d14d178a32144c6984d138a2a146c69840bb8176000a686c6d50b49340e2778eb298a7056c0af8b4e988b314c6228c4d06823152156c0f7055931e63698c7895bb070456e4b038c862c0a680c5691bb530ee3218c3a951318145444a2389fe288a675c3051cad2d9e1ca8d22965b2fbc5f1834317c91dde01080d516cd13e63bb8b2c843f13e410f4ce186da203a5b3cdd301390b265b382c910e5336e0e584a68eb3070c3ac4cd581aa1682664c53b06bd330e021880e997713342ab4cb983963b4a65ac341069a31ca658c4d71d21318602081f0971f32cc1eb8b8e8f5b31843d68d86995732ac5b083db16a132ae1ef83dd182532a62c980de9943164406f40dd83960e6c06e4c9f815a036a648c4f903dd2e4e54b8bef04022e4a645c4ef09a6148a136c26d10e131765338351164131465f78a6f97c60d4454b4a6d94da0d0c5374bdd86a20d146544ae387b60f3c5714b6d96ba0a345ee4b67858e20b25b2cb6516da0f545b341f189f207c2625cc4b07c20f5c62e4c4b98a20f646254a7f991629d453c83d514fd322e64583e107ae2b8a645cad107b22b22630cc611b0d2d565aa8b5b16a212b45ac4c6187b20f846054c0780123a3a54eca9d1812301c54d4a9d98c2301c1a08a9c98c3318454f4c0786920d3c6034c5998b2322654f8c2506a2302262ccc59069a0d4c54d4c5995460d3c6074c498e46066c07187410a8d) (q (ReplayFast.packedGroup 6 0x27560568700939314244eb49c18db20e7c2d149b587420eac4d2c0af070126860d686be931f17ec159498782920baa01dc4ed0075261631a81bf8d5a1a2a072c57101c905063668141020a06fa127c1c3049d142e364850b19b115962b2858a92c3069c0cf818492b715bc1bc469381721a4a4a6c6cf0b4229c42cf492f896212e428983ba8b7f16fc1e1426b84d61f52492c5a11b4e248636c83a2923f352c407825e920f1afc22188fa920719ec33786be91ff0dac77448fb9c920f2222bc39d0b4110ee33889fe837f06fc22b843a91e313ec2fc8eac91d715bc66148cd9e760ae2464c5330a6a1afa431c57110c523166b384bd0a720972460ce11038e06dc070809119b922fe29985391b9122f62598ebe91770af442a45b78b6e0f2245cc5d50bb612f2456c1cb01c120c615e88308b0733142c148a98456089c453c54105dd229610a8e8a81db1b5407648118a722042451c1af04bd228605780a906c522462d0806d0ab6218e36885a490bb224c04e485b8d4a205e35a85a490231004114807f04bd2026056825e8fd302bc2b7839d0e251f4e3688da68ef30bd457f877917591ece3028b9c8f5330e458e823b175d1e0e72e8d6906c11d5625c84b50a411d2e2688f448e03078412f46fd95f2342a374c317034606ac1838dad0611193e1ed89148c13123c6fe45eb879a045465545e3896a154a2efc4d50aad063e0e5807d06fa1af42bb8ad48197071c0c240c7818e063c06543138626047c374429d844e01fc14e45d798962d922e8c4b709760a0409545cf8b9e38da2dac2d5056d16ce29b83648b530af4424459d8a3e16821a3cc6b18ce0d1c63245818a2e147425e450795b206da282c6ad084112062a5889a88bf12c419e4459896e12cc290444f86361b642b886be883b17ec15a43e39c2206021ddcd8f0b3d077676f81dc876f0edc50c89a1048208d4722891e876f26841db893b046226121dcc00f000e04421dbc9eb075f0c5c0d181ab1dfa0c241838ea91b590dde3148dc286eb33b446141258ad204921b9cc5315de05745864371900a227c22f889886933af4508837300060d241b888fa86e73af45088765069223ea1b8c3431e96289a1a4c48f09220d441a280030182289a199c5ab076d054e0a581c908d20612085c45902161c041d7414f8bbe175c25e4113863615e435f40ed9b1e1692060c4f3066d01a6034848910cd02fe2338cf680eb054c0a74069890603b434b819703221a7403480750d4602fc3128487114610d42e3846d018103b60898069066601d205fc907017e108c45040bf80ea241c36980ed0c1202fa076c0ed00ea01a424284830c4a22f2076c0750dae03b2199c6d70da6179a089c4231cd5030640488af058e2f4a03ac483069201d403480c107ee2262060c48301820d2445240c186e20e0c0608b03082238d2060c371069203040d48375089e1ab4209844a81830d741b8834900ea01a41c1811306e61abc2da806909060e0c25e84db099e030444c88ad0bbe0ccc45780510a12292a1b9c34900ea120c44c837109020e0c1dd844b034e06ac51886bf082e0dfa1b8cd05069339ac211807510d10d061e6843082cf055432782ee80eb121c0b3848300ea228a0b3c34100ea01a41e68ea707061204218861b0c52059c1998ead096212e42bb85eb0c86119c35f81a3094d0d06242886300eb12141b88075120e109c454407586e201d448340c189aa133c2ce4075879a01a47538373070601d40d084a708a2182405b80af036606bc03485c70d3a1a5c1bb85030c1a1ea43a5834907720d0447888b910f22044544892513aa269406087d28773133c2e3848107c60eb42108e390d5a16cc300835b19fa2ef21a4c34f069228021bbc07507060dc43d9889086e701d40d08383094e18241b880af03660f34034848509020ddc20b8e050d7e3b0433585e3099e16743f443338666258450a437180ea06841e6806907060dc421384a708ce179a1b8c3b9070601d4227837306f20d7430081b3090201a470283cd00d23a9c1b884bc86e71ab420e8372889f02bc0d981af09020e0c35f844f066201a41c1864709aa133c2ce8802889f10842218378877301d40d780690d6a15dc2b98377084216dc22786290771113e35a8075035e0ddc21080690b6e15bc2b985770f060ee6227816680eb01d473a4333869a0d4c475407580d20f3403a8ea7084e0e0c28283b908ce129c0ce8cf708220ccc1bf43b9884e0ee2282c427070617441dcc3cd017f179c03440758706044c034848500ea02fc389837b0ae615bc2088907084e113c1dc88a8889f136c25e43b980d2109c3c184850772142445343b980d2171c34e8191032e1a5c50a860d148a0d3c3d483d70dfa04d205fc07507060f340348ea7017e10441bf86ed06e3133c0b340bf80d20f3475380be86ab133c2f141138aee0cc41bf40bf817e0e0c199837f0662044a199c0690ade0dc43c1816794560d341a38a0082270d541e68075017e01a4240838306fe059c18c83331d3a2854522834f02250cce1c1837f082e120418c86bf0a7e0ccc1aa834d06a6282c475844f14b6287a0b3c38306fe0ccc1aa80bf02ce0d341a98a0b11d60ee4227c4a10396283c03283d3004625321dcc38306fe105c240834d11921afc29f8503083201d41e68069090a129c760866b0b3a) (ReplayFast.packedGroup 6 0x85c56f81d71386001458183451389005e0d88e0f002e10140d88019042a229478188f514c1006635881ad002e0bc42028ebd000600644df8908803306c422983490b72137426f4017802e10140d889ef034a06b4261818100aa000c0ee88a509ba074c01b88d300320d444914037836a06c40d288a50986036c0fb8037047a237201bc0bb000613840758f3d006e03a403889a681d303ac0ac80bd0f8101c6038801b0b7226ac07486db0e1e395414d812283bb130c49c823d1371015620281b10eca085c2698adf03ae0014581894f0362114c1a485b900a9005e20281b113de114c1a489f3129627f407485b9002e015631583f71d39005e29884c3123a3cf44f88071036227bc4a5840513fa229447380170026015414b871f0e4a16e435d81b50d52123c0d280030176138401b820103ba1b8412387111caa0a6c71e827f001e397c2cf899f01b620e2298c40513fa13742dc81b108a60d2435881ad05e2137e79d827d0012075c1658a46898700ac0d886bb036a07646ab84b30412097c2884405880a03ac14a84c31d7a27b2261c1b1080a03ac14a84c31472239a261c40506a2000a202c4d30362085c0eb800516061d9456f8405052a26344f6440589a606c410b81d7000a2c0c3b289ef15be23520d8c055036227a420289d1052a2524075847d89a637da202c40500aa004c4de86bb036a134c23e82db02360764106800704be089a23ec055080a134c6aa898100aa2464119899a880b0154246848f002626f46a089db036227a42d5849100061384261840508fa03ac6aa83d912323ca44c084df13ca3be44ec8ebd0a62274c38487331229137e02a81b113d21384246848f002626f46a089db0b56114c1a4830d0e6635745b789d288fb0154246848f002626f46a089db036227a475e89d307aa114c1a4868713ca101400184e10b56355448c8d5d0e660c344c082db03b2001c004822d09760a02202c1b100aa27a400989bd080a114c1a4868713ca12cc001848d091e35044ed80eb09be274c26184e10b561234248835f13b214b45838622880b12cc0d8805513d212342478013137a35044ed8453069203ac26c84df07b210140bf80551232274c4f281b113d2000c26184e1091a123c00989bd1a82276c2d5849106be276448a852d160d101624684530692122c23e41b180aa004c4de85b90d6e06c458680bb03b60adc091c32904fd004e091828900aa0a2c00986a101d625242298349080a1eda009c96312a2004a350c453069203ac31583f71afd048e02a8123051a1a844e886e713f91a8609186a100aa0a344f4893d88a60d243428f3e8d4328e4091845306921a8449e8003051a24241a88ebd144126fe1a88a20927b0a343b284d3042e2b7c0eb80051606253c22986a10691048e02a893d024625244d4ce0f01d525fe0028dee92a30f5c4f4446188a60d24245848d08c124f602a89d112960f5c075405580aa134c49e820d03a524f649e805503620aec35b82b70c522f024a7c90914420d1451948d5929e23541a28950927b0aec35b81b1127a076c15b805509a61d9435d81b5034a046c6aa80db04be2f0450a8717135124f602a84d3023637dc106897f052624f202ac00301d60a4c02a80bb04ea3af41a18a2080ab015435b82bb0d5218d40d881db1bcd01560758285051e076c15d84530692122c24683f716ca01544df4b6589ba1adc0d882b70b7209fc00481d8961b114c586834896870fe4461412388a60d240be8122961b0fdc3db4b03891e1244279833e9353122c24883a91351214e15e885295f313d429149ef87ae004a4cac34b11db0d0c476498d91ce0d144f74359859609fa199c48b091e18cc219400186b20004199436786ce263247ac9b9046a2652262c1b50916069424880e3198223d218fc4c5003e0c7a4d4ccc113511ede3148d7e88ab18cc16a4453891621bc229848d0f6e1fca229c48d08aa3c0422886b10d52114c43985dd1e621a22229c48d10da114c434445590ea11544364039897612d42ab4037806e00e413a4ae5800a3b5a506ca0d1e46270a566c31709161b4c3228a4288cf119c66d49298d8e24a21ebc4d315990ed607483d707692b8619e877e95b31ecc16847eb80961faa56ace110305150e043854304552b3610b8d42957f190c345426380f2098a55bc59f155b1ad435386348f7b070402c87bd0b19290e27b8cb28f0733c43c18cc91c550c2e67b830a934306ac4d046e99d521ba20c7c39b031d278e3218b428f63133c6814701829a2ab2327c5710e011726265864e889f122c227413d858e04f22a6c7b11ac90c0e18189e28a5335a42e44299858e0a62264c4c90a99050e0a185288ebb0e646e947458f6610ca1b4cdeb060d07260e4847303050cb619687450eba0da434d8a42955b09dc1794a7185de0bac2a0851092db02bc4b646258c36189435f4a578b2216647024a4f8bee1402525c6d50c661692326c6490c9a395a1b9c3731b3929162b78d0c946f04bc3028a488aa713342a94a3194622adc1a58c6a94630d141a18abe94571b546d34a27955a0d0c5594a1f868a0d4462a4a1b8b2e1dea50ccacd15c20f3c5724a158daa147c31a47e38bf61f8a508ccbf0859283e357868c94170d445e54a058bf60ada500c6ad0d19272636489c88cb3041432c49eb88ee10224f0c34316a1))) (q (q (ReplayFast.packedGroup 6 0x224c18d84d3096612c40158ebd10123724056820b03c61b7c008814d137e25e447d80d7123926fe0158d55011e224c40481e30022082c11f8d550966023c6e486df029a02b4449831b09a63aa40158ebd12ba1e642ae80eb01ae071c6e089be92871d944ca8943069e3af45014a0998ea09045984a0398da090459749fd931a27b45c8834f04662cca4f9caa9187a0d1461f48c19182253a4f8ca6716420d145914983834606cc0714827834e209c14e422f867225a420c822f01d5246e48d8233130527be2f68e79011127b65978233177127a659a8233177d27365988233177526e635586bd0b3d267e4cf899b139a0d444dc49e586d634d21a3c347196a31dc1a18c7093b71574423495d92ba28bc567834315ad276654689d914162a3a4ecc343068a2a424e9cd2f0ab523de47b8b3493a327341208b3506a22cba4e6cc7d06a231b24e2ce130865270e6ec863491f728c447d8c64937f1c4c729877e937b317459449b9846a2efa4d5c5011a6126a629885070ab5269e463822b05de12ec13f49a3977e08d463e499f958208d4545499b977208d463649959582090453448e791ce35d248ac7d504de21c22bcc57912292636545823314d126265568e849303252c7428bc092df13644b78039118925be0d481a11dfa06024b1c4b103e5254604687f28ffb09bc3fe4949929208fc11e8b2a929f23d42aa493d927a08c411e8afc929722ec13782bd0fa109b60ed88e906920abc29884bc831b09b40c64949963e0904621493d963e08cc5d8420591da24f41208b35040a29a249ecac118fa0816102818c9273076c47480eb19ba114a491c6cf0d15012601580ad03b623a469c84b10966023c4498dc9013a08b44918049062123b626c88ec924f318c62f83df16d5248e0f98e1119ba03aa020c00d0081247e40c825a923b1d7c0754919882e06920bac6ad0d4618d20b5c17502d603aa1f2c0ad117e0f9248ac6b50d4e023c0368533092e22e431a4495892a097a484c0431ca6247a483c3f1036924162ab88630ab5240e09880ea91f731cc1a88ab891ef25bc59747eb8aa21b4430c86690fd50f961f2825e91eb37640ee48f38cea122a476c8bf0aad239e15384c691c30d9c2ad48dd945a21c246cc48b09792356139806491a7106419c48cb854a09fa464cb4110291ede2c787b6918314d40da48a5840607d243bc48f013120e62b68dce8fd7080c25e47bf89aa156a3dbc515099a165413a84bc8f170c4404e477d9e7609f4093852c8e7f1b3c371cd310d1114b650282b709e21482263c34904fd111622289a0889b191c22644af862e19340d244378f2e372c6a04001898e14b421b85ab0efa12bc39f86e300011db607088d7020239e23abc1511a351c7e2028e6e8e1f2e6c6618c588dcf1b9c2d08daf19c6037a373cf4909ae3a1a370cc4915391b6e46582ec8d7f071c18846bb85b61e5a35bc1a5000633821dac5ab07691ac635886b7170e0f6c5bb46b7879e0f445bf46b197062e2a225c08301d50d8e1b183610a7e112a354c0d7052d1a862668d4d1ae1195e61a8c1106a20d0c5528cc3183518ae58c8b0f06a20d0c5328cc31621000e00187ea8c4b000c52146198006295a2d3c0030c4916260018e4a8a63000c464452b8006241a291c00311f5141e001890289c3000c46044df8006141a262c0031c59130e0018cf2853b000c14e41138006044a1bac00306e9130600187568923000c5de448f80061622246c0031c91122e0018e0488c3000c6d0445380062f1a033c00300cd10e60018d06880b000c3c543f1800621da1b3c003124d0d260018df88667000c7314311800639b214bc0031a4d03e600180f884eb000c6fd427380061efa123c0030ed9080e0018d7883bb000c6a341d7800618620dbc0031a4906d60018cf48363000c2d341ad800633b20d2c0030d7d03ae00181b681d3000c72482028177000c0b185a680e7000c3f5833a80ab16e46844019897212d429140178a2212cc6aa4013897217a2001c0190362383c0018351002606c400b8657036a1aec12f84d903b2001c72f8e0f08a60d2402a817f1d7a10e44d182331311006600b80131d7a13640ec800508a60d2434389ff1a8a06c47078003147223b44794013891e12440098019006f3d4c0ec40198026123c24884b1066d004e0d88a390026134c074801708a60d2402a817f0d7606d4354848b034a12442cf80db074e06940da80db0006122c2488cc1098a0d4450440138362383c0d8840301d2000c05d8003098213840d886bb01d201cc4d481b5091a124451c81d303b20824003825f0032004c01b830d0e1214ac296822b06cd00de399831f132a280a009c0130b5628341a8803681d3114c5b7834880ab0154230801680ab01540d88e0f14723af4001827501d223741a889a281d33af40748a1d01d6090449140eb9d7a130c11a898881d306d435d81db04be06c4707800314721aa42cf8351120a03a4261823511b103a60d88a39036a069406d8716817724141a88a1c80ab06c402a83330005015602a8503065606c451c80719d7a1dfa00cc1b1003228e475e894e80ab005c2308503062100de247848d11c2350447b4019927a005e00984530692101400b83f11e46273200bc4050362004c2298349002e273445284dd11c20064001835104e6270a00cc1b10026) (ReplayFast.packedGroup 6 0x175c718821d03ca3af431c826f1d7a35a40248f2b02fe05e44a582350fb210943c285290efd08d60848927046a2d2a137cebd00da0974058826f10bb00ac04c485584b602b46e4866312a518464ec823512b9096e012820b194a096a04acebd039e15e4024830f0bae38c410e81e50c22372412e80b1012a18e64a583e884df222c13783e88c2301b42ba88b91559175e0e7820912be2452296caab188e0d2c62643e9937a090456d438d805626ba137c2bf04dd073e0e78914840b18e4301806d11460ae20e7c049015a0e3410281cf060a254c129c52d1aa9073e10280ad071a0c6c0248307044a0fa401581cf01b6037c0e585d7043a07940f0825311ea0e0c30845d7815a0e3410484819a961c9a1f4c049060e088c10280ad071a15e40ec84dd011e202410481e103c6004424080db0396012418382e10e560b6c06f885502020e0c171885d07d2175a42ec049060e0b8439582db01be21540808b71085a1b3c65f48558706012418382e31b4a175e34486cf0c211206047885c840b02b4102838d804a082c1c681d8840b02b4024830f038e0c2411182251d7a15e418d89530056198c795817f02f20814404820903c6004407c84091b7212043588a7f0266175a41dc48d0ffb03e41e347d18cfe0692308c87310921844437448192ba1204440457980923bf426c831b1aaa076400486270fa215e4718825d035206843ac8d1103051f4631384d90412247a3e0c62506751ede3db8b7b14fa0d145c047b78f6e0d441a18a768f6f29d41a58b728eb30c1c187867d098e37aa313c4d91dd9180e30185ff097914fe29f81a48c3b1d64563452d89661b7a098c31b044a0b8425e80eb0c1204c226fc61d0c4e0692254c67100c51256408825a883714e425e43e5801e04c209cc109027109be3e8826f10a908fe075843109be04c407c8408847b106c2194205863608b42ae820484630b840418400840b0b8407541d58ce219f40d240638c4218c40d24049846208f4024806309a634fc69c8007194e0b6411582270a82393418b84c280c7012411e823100c6329c102802503aa12cc739822a840b08c411e806315be1eda031c049047a08c456f8063126a1f3a031c511096634e2024c231023608c40248063047e08f456f852d0462355a024c23f047a08c456f84a90a5a08c42548205047a15c42d0802b1126012404c4205847e08c456f829f12f20814024c0d7009108fe11e8231047e352c03183e50b42369c6cc892080c700940ea808f1c82097c006806287cb08fc11e823115be0a7c24a80ad1a720e36047825e847f08c4254823d04622b7c6ab8494847b3744118cebd071a0f941188ca70f82134c3b2820d042e07644a48005000e002416c822b096e150411e8a03132a0d144a18a090dd60cf41b78a89134e262c4c0423d871a08c43e084d3042e25246fb823f047a239a3e0c38d04621f04012821503b2252426e87fd13121ca23fec3e511b91f06118838d1d7a1ede2968495847e08f445a423187ca0e3475e84d903b2001400380251cbe1254118891b13da26341a289fd0f6e2732118c38d07ca13640ec80071cbe125410b893d1dfa08c411e828f15d91ede2cb84f319c223046ed449587ca13640ec80071cbe00941c68ebd092a27b44c6835113d112561f284d903b2001c72f8025071a3af4118823d14c62c041a88b0487cb0e3475e849507ca280c3db84d30eca08340ec89951a960014375834514111ede24a838d1d7a0f9450187b7004a082c0ec8d4b096225a4504834311ee090463e47b787ca0e3424a8ebd0a5b27444ca43e589b2076400387fd041a1edc3fe84d903b200141068d4b0dd61f0401284951d7a0f9429689f28ffb1f0426c81d9004a001c00284951d7a08740f287fd0ae223ec19d8db91ad2105c29c88e108011ff63e084d903b2009410e81e5000a125475e88fb06763bb46b447c189b20764004831b041220ec1048d4b042e13640ec8025000a125475e83e511f625e4407833b0752096c4088acd1b1512561c6823f047a12543e089490ffa134c6fb88e7851e2bd23fec23d047e0e343e08b45092a3af43fe821d1a9600940ec84b112d226ca3fec38d0f8208fc11e8ebd167a082c4e547c189b2076400387c1041a1ff43dbc79d19f214e420081a90f6d1ff63e084d903b200141068d4b0dd61254012823d071a3af41f289f10a5b14b440c825e8a5b06bc296894a8f8313640ec8025092a08f4118838d043a1f043fe8d691ca629623fecebd09b2076401289bd0ae208740f081e5000e0c6c29c8401097a19243fe8599034a37645e047fd89b214e448247c1892a13640ec8025043a07941c688ed12de1ff417f87c0892b08f411f838d1d7a085c10a8495116b2cf44e58b44892b082418d84d903b2002424a883b8ae21e7467c8539102206a42ad86d111ce0d9a24ac4d903b2001410a8209042e08f4118838d1076352c4078a5904aa125241dc4d904123bb412d438d9aaa3aa479584b309a6023c48e851110762edc4cd899f116a268c1c6860b190208d45e148b5846208fc45a499f9d0a1c5a4cdcd550966247428884d31d523af449ac9bf1346266c4cf834d01aa24d24dfc231047e2f445e4834d06a224d406a8a9290773554259891d0a22134c7548ebd042a267c118823f107524766aa808f0056224c04c8d55011e)) (q (ReplayFast.packedGroup 6 0x10c41e584090b8e023c03385030caa01640e080c50de21bec3d28db50a9228ea32ac7e10a921f5c32a87da848323dc36c82650636019c28f806d0a3601241068cf90f3a06bc12082b105b6076400484c091ef019c10b826500ce147c036843304821814719424180ce147c47b82650a2a083467c8d4b0a8e3af45e08240839f122c0e7496d8866181416849639a2a0c3a418c2c710610996132808f80ce023c08d495f819a06b42f6494b899e19b424842058d061a1c3388204929301f41c049439156355247bc06711bb146c6aa44818a62155a131c02904c5023e047806711ee23740568765041a120247bc06711ee14746aa48f791ba019c036820d1011237604788dc9183134c6aa4639862e06940dbc1b70c71023e033851b1aaa023a45ec6ad1179023e04780df073a019c28d88c114261baa460c08f00ce037c2cb8e0f1d7a2304120c9f10482313c55a834518ad230604780df073e019c28f84331c1e0834360482788661b065448bc0811f1d94033c08f00ce1eba2fec0211322026222bc6d10bfa0692033c06704ca250c036808f00be2304024845701a6035406685a50d561b64368843311960c3a236c5a5034a036411e80ea88af250c036808f1182019c10a820b11ee16844dc859f07060364068839f08661b045448457104e03ac08e8bc1011e01446f4886e88af250c03688c111ee012449288f71286023c46085a1073e10d4219806d0b3e1a8c06880d908ae26e4030805f1c2a34cc236808912420d7a4a1c8c1011e018410a8b37127b38644c448f79c32023a27ec4fd0c6a17ec0fa48cb8122384a171c54105c522f62a28602840b08140d2488b8da2167a42ac4d5117a1552247c48f013909e66c7856b0d5e074c0ec821d000a001c133822b04f119961848d550db612d446543e580160f92331c417086517f6312833d0bfa368a171c2e304510bce24683c6811f019c13288c10cc6071c4b682f3011e254c75e866503a612c42a388548ccb023c1798ebd11ee023c4c588c105e626e4331872b080a16841cf81c712da012417a8e531116338419d821d11ce3a1427d82bb08a20634437824f90ea093c439464993161cac49e408f91820bcc4dc85a10cc6071c03380490122024c0b480951aaa355c66e84b1011e114c742866485e72304331806700923aa406f898b1942068c4a985990152397c26c87d90c92074c0ec855b1352002429a87d105e60c223e8c7d1098d24f62198a49086a10841f788e6926b1b5455b49278f8210ec19d41a3834606cc06d46639182012433180df124e24940478ebd03b2001467088f6924f2304331898b0092019c6508efd09b21ba40ec80070012397c18783070eb2153c30183668cc701244608ea90cc624962cf86d1061d089e1138229000e248625981d8911737dc0b2888a923f241417187c0923b087426c8a289237000c19e47078e0e076400280091e860cea383c4b1096a1c1c19d4905800a002c70d81d891ef2574120813091db0c3c473c1c70305238672982b89183019c46e47d1855e0a9c10e46118d5a0b7c15c429f8406114a119c307180e09fc6f5418d8ce61f4204ac0d7019e03aa033c095031a019c3ce8dc51b0502561198067012a0a7c6e4895f011e15d42ab86108467019c6b4879d1ca602543088adf1b66276411981308c23019c6b480951ca62b7c30848b58a9e1b442a886711147180c0d248938d5a0b7c15a4279861209e436d41f3808a07ca020c00b0081222e258807290ab222c098c13114da0d4459f42e1884e09ae001833880cf09ac0c688551b4e1b543528571012a019c449809504d601ac128809504d621540c685a11b4e1b5403386d10db20c6c02480d9086604bc17080ea80cf15c418d80491afa00943e5825f1b320684033489384be06bc2da426b812a224c13542e185c20c22135c26b103d224e449818d10aa369c3688049015a254c1874893812a355a445c24115be2572440c6cf0871218e0e881d3000a258a42ac095046a06342a881d2831b02540c647df980e1c0a2dec57106361b546ec81a482632ce459d834b14d5025604a85bd1b4e04c436c85a11b8a35a41d145bd8b7a02540988db700920c2418387d98d0e19223c2c3dd0d611cb635883e1195d19260d081a91e5d16f604a81310f3a07946db81a90ae20c6c2de86d11bd6369c1a48da28b7b16f404a81310f3a07846db81a91b4e1a8c1798d1f0db21a942b88e85035e35a47298b9e8b7b04c46b480950f3a394c0f081e51b6e06bc0d081a90ae20c6c024830f09b23bf475481d90c92060c00482f304fe131c2de86d50db22922324c5350c73192425e4041800a01022ebc6091dd504c60988095004a082c6a58d9903b213644924579897608b2294ca1108690fa635286d50fbd08167718409082610ca098c095009204c4102425b86a20d2c6428c8d07a2321a098c6d11b4e136429c8571063619c40d28dd90c06218c0ec82d1000a001c004821d0802079412888c5026218242528432840b025402482050ae20c6c74286d509b214e46ec81a504470b8c1844205812a012411a8da70db23af4187830905b608941118205043a1cb40f1825104de0e3412d426f8636254c0e389c484b72f041f4423589b23bba102c20905a233e410281af09b20ae43528da6839f12342044095839e096c04a88550af2) (ReplayFast.packedGroup 6 0x8441118e19045f147c36a8d610ef2167c6d382d90232001c007815105de2cdc0ec8989096a0d62111c22f09b235541178223073a0d1426c85991d7a01240d181d91dfa001419c833b0f8210444ff866f0cd21eb42048868868b08bc2cb822306033af4109427983d207aa117cebd073a084400b8049045e396413c802b019e035c18089b91ac20d144b98d551e5612c419d833700e610447378163077a1eb420482f6868b01ec74c89db0f150c0611788dd04f30e7472c82110ef2241419d84b1096e11940ec422f84463af4024822f0ef509b6368868a845f237411182111d7a08bc024826c845f01241178a65068a2c42117c0490486300a111c39d0422085410580d5044623ac4b48ef709f62a2411789ff06ce204413c804917822c2a13cc049046e2f045d0426f80922c6411b8baa845f0e74111820b1b32034406c80d50eca018402f8211137208bc3bc422384161d9410a8ebd073e0124111426d961e090c6084223904e2cb2108c2110446167470c8ea901bd088e00b80490422147c6008ebd17ea088c5fb826d073a08ce6878406844701241a18c008423088c00b80490422037c119865d17e908ce00b804904222a64111834f17f5084600b804904461d9437382108447005c024839d1d7a2fd41118c0106862fdc1368e53009208ca136c351153108ce10a8ef70d822f82111c0171d7a0e7428d85150432088c509833a8447012454c8bf5068a2fda108cbfb18020d345fa420f85fe0c0440041eb8a9e154469888a2802f005c10781eb01be3aa42ce41eb841e005c36a81eb059608246cc82111dfa13642c886e9049e076400380090952397c26388ce8423005c10781eb04120b2c75e839d0daa147c4dc8e85125e0844184830f0292071c039821380921dea108c56b0daa24bc6b08d9911723454108802b14aa05846aa817f096a08ca108cd991d7a012411187a1009208441f483510425088e73f89b91d7a0124111891f0ef507ae36a851f043a076c474826d09b2164412781a50872376445f81ea849f19c429a855a83d7147c10e86d5049e002c0f58e5f1b9e09ba136c6d50a3e3a146d3892f131215ac26e88b904f1083e00b851f147201bc49e420596ba27845a94017840a10ec38582051d52005c102843b005629544dc8095087a358410782d1024e1992107c43b087a0814107839f043a0c3c1368432887b08140158017041e10ec52a89b9012a3cac368859f0dba05fc21e82d1060e0a946f5443d9b8a087418382ad1bd510ee46e820484db076c474809102d2024c2ae8094841f081406a87650e150816107804904da037c65081a30b2e0e7c2cc8efd09b23af4102855b0a6210cc20b877a84df27fc6e2891c840b068c102426d9c32083a127c1db11d207d421d88a484272c3c11d8c10842301243d3420f841e005c1088213041239fc06f839f13161cac16882b9086610d4136826f0822093c26e85f3044b16e4112424f8576037c75e839f073a0bd40f1840908a210f40ab8477049e22bc2e688b0887b01243d08ebd124a0fa40248657047618aa1f4ca8706a22e92137c435086639fc524873b11ce2974492426d805e3c2c08682659cf2254a112c6d10775084e1078e7f002e084406f839f073a262c39580e5043a394c5e08433086a292437e84210e76224c1f78d1511d9083e10880df073e005c707820d041d084600b8a390eca082c2d0839f041f209c07241e380921ea2072c0491035023e4398e7d10d5005e0478ea9002d023e00b80e503c6023c06f8599194214e449d82e307ce06944a982d1061e154430141e3802e039429c821b041e36645da81e309360b441f488170571078e29c83e70cce0b8c118893b0b32164423640e581ca01240f180df043a0e7475e822483c7386400b40e5802e14e449d851b0a2a23bc2ca858f097a037c109880905c60f9c30486670865023e056864f05a1005e00b8d99011e084403d81e3015a0394015826f013908461098cd4811f005c056864f0ae236641068d7d12a6249200bc017042216841cf8e7f1372023c2a187e905c610cc21a82d1025e088c16d87b30ff6394c52486490e76258a111c229048e0c22108c08f0422088c0b08e9913820b6c56c84328447023c10d82e301be068c654839f0b3625b40d2408f811e16841cf89b90a861fa40248ebd04460874112ce530ef5088e75e804900be018410580d101b210cc1178a8917822cb2069c0d312bd023e28d85430fd201243b2820d1aaa24141138ebd0e561bac16d82b11782316a024c08f00922452058c41706f1019e30182b48093099405880670b1e16542668049044a088c6db879d035e02d427a8d911c1a09b4707841c844714e421e8671044510f618d8595099a16f41f88704844b019c28a851f04ca02c42c785950b2e1334024820d092a33e43ce82250c72068425e8937087a129c2194585899a156a2a4cae91b9a2dd221ec4bb099a3b52120c08314a102c6058811b00cd03160c1830e816302c404789148163019c3b282650636019c28f806d11ee1b64024824104221e7467c80b11ca206940d087cb0a36031421e86050c060894183830908ea060c6f18430887b019c120851f05a1031618d806d0db201243ce8cf9016239440d28d19073233c405082bb0706023c033808b1b5e026c21e858515ce2bac16886050bfe))))) (q (q (q (ReplayFast.packedGroup 6 0xcf2173c2e70ca107e605e81f90632263c50285fb024e12bc3e385930b1e1f223e3c0bd03f20c644c785fb140a049c25785930a26067c0d38a8912362a72257c6d5095e13020fcc0bd0a3e005c3e3878b03f11f1e02480bd0a3e1e2c30f87c70a32144c1718593095e077418447c7817a01243e347c98a3e005c12687ce8f8f147c30f878b0c521b545f08bf305c6164c25785890f8b0a2c5ea41f983f2238c3e1c0590f8904b600e8d28809f04b4027435783ba0d5a2cdc7cf05c5119602480c286af14c42c241fd96320d4453240bd904e02f207ec0771291030e5af8b4904762bba05ec0c3043a07f4628834d08662a241ab89bd08ca02f407e4465818608740fe80170f8d0d5e00b808b0b361f0c3e682990f91030e23280170b2e030c02484650b1e165c00b8be90f460d5c42e482196162e8411b8be088cb005c232821d0b4231441d18d4b0f9d030e06187d48b3720944178820809f02dc027446592da258c2c9859b08ca01244cc843301ca352c7128c5a92db119417e496380920b8e5f182e3152d11964a18d3a869f259c23286de85c70d3c5f440e580920394171891918b502260d7808892bf0204075493d91e619a43128da2844320d4110886092771914183493783123a94348492f896a0762492c5d90bc212f248fc48d0785247605e8b2084eb361413a8d6e8ca3150432849159ca613ea482c0f704fd0bf602482fc9207005c1d14445888a03aa061c0c3164a2fa2423c3f1097913ee5448337108e13ec15b48ef8af623ba47bc017013523be05c826091db25c443845d19bae00342e848eb80ba2a5a2c5c5670b15237605683e691a703dc14043798dda0de2464c3f919b522fe45f833c871f1f541c788668acb1b744d5438b8716159245fcd510c491d6e0d3875a82db05dc0b680ea917b353c2be8062916319b41f848af82e605a407547fb8d6a22f23c2c4b11b5107fe5a78c05051a2f5a07bc0f703fd1cb63fd85588d631cb435883df0f091ae635c86ab0c69229626a85310cd215521afc01d06bd2006164880117dd228e5a883cf16b1227e24e845b995621a2222c44508b50b6666985b901f703ec07b82d904f9200655d880091332db461b4365803a0d92449cb4d17e60a345ea487d8d9e18d229fc4f51011007e5a0848a803b14ec29f401b8036007c00e8aee90b704143f94839955a05d4440878a905b150429e84de90470c642fd85309003200441148298d9e270a40ec319114515262a48c8f07a2325240bcd691ade1a4a2e2c6b50d5e17143764811980a2d3c1f08bf4901b359c12f401b961e006c5a848018a1a142441247fb89aa19d424047eb840612f23a7c4b10e9d180e3018ddc8bc712ec2f147a18d6a0ae23adc19f030112be36a84ae8d53147c4c44455819e1aa2207c0490f41086e10d845482730b1c09c43878b1e23220fdc387081d07e60fc81fa88cf1b4c233472785b612d4259875b0459080e0ed820285f3005c393410b85f2042a138c27116cd1fa666e82b4860722644028303113d1f863d387f28f0b0f4c3c28c9a8fb7180c15b47d7858e21fa0ffc0fb01d507e647481ff03f2236a0fdc8e9133207ec47147cb89a636422e6c8730b9a21d23c5cd1d103d053e0a7878a863b07f440f4151801e054418e47b38daa18d20fec1fd17251cb6657872d192e1ac21b8c49306e10496424883510d6049443347a7820a1eda22dc0f90a450dc61b8845b08ba2032304c5510da2368c69886088f3b147c3d987a70f3a1c1a3d3c6d113721e9a3d9c6d10f53169441c85a08f4f39fc4978989048e22e23cec1db11d21b442a8854f0fd6270a3c5c5b91be11de606c80d101d51db62e980ec8e0f386410e42798da2076c47482788baf175c0d247058daa24ba37ec08506c11ba6048809300211afe18786bf06111b9e09688ca8d830c3c5f0466789163a72332c64504d9195e357868e86d30da418746558c061402101c8e9040519261e0810f01111126312891a8423053c7534017802e374410842ed830e06240118e1080eb01d42244089834e022466e414d85e2053426382ec8c73126c3b6460189aa3a2430040ed8daa216c07684d50c6918ae13f88ce8c03093c26f45f384e6240a2f3c6010a01171e2b88c608b7b30a45ab828d17b503f6416881d01fa20a216cc31701d5084610882d90b411676557834d869a0d4c1a78c4c8b2b1a94779434d95560d34559451b946e10ca254c3fb0bcd123e16e82b884531504114446d863212f43018349025511962a081a4887b000c46980ea887731b4560835118f910e609889d9047625721cfcabf08fd0e766008a9906a22fd21accc01153208045ca434597422fc411c8be0842308441ce82d9002e2b7c02481d303a212c4002833b0ef50bf65858bf104862f8216cc017023508be3bc804917462bfa111c4f10c0d084600b87ae8347218417e8874802f068c75481a3002e23742d041a3802e037c10c8e190b41005e00b8211073a088c0d180d501ae3aa4015851f0daa3af402489b91cfe35842cf892f1b4e05844b9877b0ebe394c3a386b7091e0874212841102c618b43d682f68347088c28f86d51d7a0e7400b8211009208bc26c82d91cb2394c70c81a31316087416581d91dfa1c1c002800706761f0419c8e5f13fe19bc334842505d621f216cc2230a3e3af4024877b002e) (q (ReplayFast.packedGroup 6 0x9ac10788fa8607037c1cf8691085a0d2c20886b106050e7e24e839e9357173c06f8965002e0c3c183864500c636c43acc0491dca0db43bd45cf81be262c00b8431086a072c251849d01b6327c05485cf0ab21d3c26c8e5f03b2155c40c8d31001214c434686050eb1173e21a80df093a25944d58691041e173c63f8c6f06a22b0a4d5c0df086a1274251872b041218461688307061e1844344439f873e11ea497c629125d263635386af0d15229e1f388a70539160e2c18d3c867b189419e493b89720b7473b492f8eaa3a723e4cb5d131a29ca3dbc0af0f910d2e3db88fb052a0d2a3e4c017074112b65fe8bff17ea12b45fc427d803e0ec213dc27b04fa15f6004892e865f15f419745798d1224ec34840138962004a172cdab0f9104c647d89d9046e04c2041c08305ca15e446949a78ea61082452c0b511611f960bf88af0d7e1aac35986888fbb1f7446686908fbb1a943568f351c051d1e670877a887723b421d465593c603a2130cdb904c223bc3a3464b85fe1fca27dc01709f6037a307c6ad0d462292185ce7b0615111e73d8d6f045a192c22344d789ae155c40c874f1c5e14dc0028dde89f7183c06d44eb83821f72059c1af020202ca0f5c5510a9e19540f544c783c2352a053c0a709d61f921bac375098d0f6e04d802909f50f3e1ed83cf1859260e01c8014929713542e985e4840329941008af68e071c0c1c0485f8ae207c2089c8b91bb2044a2c3c58710bd1cbe5588bec86e30dc443743d598560f54619459b8e5e166a0f5c31903d51c7e38f8ae49097212c43d40bb835602ea1aec62906b920863698af2866315dc19842558a7a09523e8c6a50fa11df62dc877c8dc3260c3704649835e19223dec06113dd138618c84e083d71b440f540ed81da1682384c679129500061e880008177067405d4563872a1ef22b0c5610ac61c223c4c6c90f11113622684b51aed057e024882082bb16cc0af815d15e1268e708818692bf043c08680108b672d8c620815b163d022604482b487cb257c1f285b28f8f1f1c589425584aa0f9a4afc27f12be16ca4cfc1e115110a3e147899e8b13162456547c597c21f145f9428f93462d841478c0493470a441498b4e933f2f845f9829516990e3e1c78870836706840d9499b931e09f24cac535062e33bc0a6898f86320a9c298437b8e260dec2bb833c864310a4190498d84022d1a022ccd70d2601124c4c2dd03050f666158b5b07b230ca226cf05029611324c0c009146911163588415882a104c2224971854e0b7c0d245f18be2047c5624375862e09ea0c0c375030109ae3a0826a83fb07f458747998bd621a23c7c6d319b5095e7588d6904ad02d63cc80b501720ce212bc78f1ca612c412b496d8846390a4b1c6690cea12424a8c78f144525263cb8408920b127435848e39816304c1e88c0c916335a472e869290ff361c1e98d8c84cb262c13289568e0702dc0fa40f18e06285c07780f1012917a600f85e8889b35dc78284b908991e3e6b48e530f1e366c12c485d805e388a426c351153d20be4628825835206840c04265821a043c13247879b3e09720f6c2a5054e0ba44d080ea808b288c0f68c91008a0e02059c0b30f0d203e1bf80b30b651f3e3538a0e8bcf1a9450043318662179a3e6c0071d411ea61d28dd285d303ac17488d28b7f190c2df4781801a3b823b6cabd18d20d4463d472f8e5e32641e88ca28b3732dc64e83d5195916265718ac907a22b42296c6a50d5a1ad42eb451f87862d0448f45158a2a09f45a085888a2b0bc40a681a91682241213fc53714b503ee07d827e89f705bc43b444993f2365c5c283d516f50d2e3c08bdd191a0d2c65142bf909a0afc43f41b3835206cc22442fb85f61fca225c07707010d761ff8e9c86af22c41bb431d9a621a2a126c00301d601cc059801081cb01fc22540bd81e61302036c0e5049a01b405e831d06ae0e642c8821d06ba373c52789150f150d7603680e506ae02f41cc831d084e27fc19b821286af02f4036831d06ae1b643d4435780da0c743b680e4863b01b410e831c85c71e2c48a877a81cb01b410e80bd01ca0e64126806d0db2005c2cf8da705c61f3c3bd431d85920932171c747122a109c160424d80da0c720fcc52d143e289a072c5a100db012405e806d049a147c28a81f9099a163c2cb86d9153a2f0418c8a8903d613ec072855b0ba60d74328424d817a093403686d90b1e07e4289861f05c613341ab424d859207e6036859712c50396060833d001602dc2d9871280db01b430f80e5049a164c0fc424d817a01b428f84270db2005c12685a319fa1d1c3e78a9c85c70c643c541f98a3e1e2c18c898f140a049c25740e580da02f421380e507322092072c06d0a3e093400b859a80db01b40fc8bc1151210c2036c1f9017a1b643e6806d0732164c218804905fa266462d8e2501c901b62d1806d05c51f3605e80171a7600ac28a80990016203c1cc833b0f99203e05e86d90b4633f4036880f18b5209e6898d148a57104c29541f983f202f41cc87290846209606087cd8092316a0fcc0bd0db2168c036872905c502f600b80bd03f21f3410e88250f1628140d78cf90f9d20960fc831d843a0c7218ac3150b3d1f360fc80bd0f9a087436a85fb1c3e18d23e6c1f9043a1e2c62847c98cda169a3e3c9510fa919463898379016e) (ReplayFast.packedGroup 6 0x18dc35986430c7e02f46c08157079f238c1e783d482af055c22984630ece1da43b587370f1a1e7c26484cb182208ec5d244cb9aba172461c44c98ea22c744888b0f1612244c58a8afb1636132c2d68e930a5e13242d885ef0ac214243c4445398622ea411d8b1687df11d404483ff07de24043698efd0d121acc6c483fd1ba635ec1b2839b06d6264423e8212830f05d4344410d8dce3342044c02f01123a340c340898b9e3a946e984a50da611d42118429021a3bf46fb8b8f08fa1a4436e8d8909621acc3228179017a246c2298955021a00bc04482090572390411486488113022415981e1044d114e3948ce905a207e413985f301a2393a0c3c5cf005e374c67484a50da611d40c38b8f08fa1acc26281af0b12114c1b7821288a7173c3698475171e1acc6e984a5005e13140d78589060a3a9477e86dd017a37dc258847d12aa05e46748453002235841d24453835e11d46c48dd3094a1b4c31a82b508a516266e988c30ef22602229c21d08a602b43ea872910d216243978ccb123a238a0c3c5cf1d4a374c2528475030e3aa434845cf9d4a11d40b28efd0d21166e3168e0a8acf34dc37e81828ac7262c0f6ce150f5d03ee0f680fa8a8f12d425887811db9144636884cf0cd2153c2c788f3108d14163488e511b6112b61cc8cfc8903165c65d43a192060e8223fc31b0da206941b38d3103ca38a2064c6c71252065406442698146159c1348562865b02943da832d0ddd10ee29b85de88431ebc06f44058f5e038a1dcc3b903490f9e72d82b2858b0b1440f43d7838621ba1a5c01710e10a7e353865684cb164c0eb866684c7005c5d9425b841a0864036400b8a7215bc2eb81ad1cbe0f9c0058457070106b605a869281e312342eb83ca81bb12744818ee481af1a4c1c081a9034206bc282829e813f0cc430440758662191a022c58904b6166a018ccd7008a14ac210401182ce3bf4018863302ce004406b80dd00ea1a440bd80de80eb004406f80310c4218c40b380d702c605ec0148011038e027c06e80170e46038c38f87411cf21a641a580f514e201d445e81d881bb035c008816702f2037a008c0d7038e004464f8031059613ec1c180dd084e0492008c0d7038e059c01480cf017602440d680950022012c674821281af059c06b80171b4a33a4348820f0875035e0b38031061e0c1c3678645122d00c60b383d702ce3bf40b380f101ae00c424081148063035c0b380f1022a071c64f80dd006200bc0ec8953096212cc2a383e7087103c613180f101ae059c168820904ca3c2c3a243b98a8208aa131c0f10606035c06e816719d209944bf8262860711c43484263841e0c0c47d40f181ae059c4c5872b01e2059c01781d90966082406b872b07723c2c131822b10121e84168426382ce3c2c06b898b06d103c620289530152257a06bc0d707ae059a06bc0d702ce1f7c04881c704c600a4391871f0e82257c6f281d9096201cc3bf40d782ce00a406780d701e202ec0758091140d11e64b6843082cf085c0b3445f8d3627ea22dc45f06490a8e15180fa81070a9404180ea85b722dc2a588b282cf0b6c7548166886f005c34a4311893a32aa0b3c16706e10c0e211833885df1024208843682cf0c0c16d802b0412033c06b81671d7a076425984b508b6144436f807b10121abc024839d041e052418882ef19ba25d222dc4b500920e7410781a3130e25dc188416782ce0c0c16d802b0d2211dc75e83bd013a01ec6b983bf80920bec1ce439f80922d3a0b3c16706e33af4209433f8f5a21a20b3c30305b600ac4b281670d22076425a833f073e032c0a9814502920f2435882f706e10e7e348820f06e301241ce433f8056076425a84b3067e032c6678145029605241e480490d620bdc256433f841e0dc43b6416785b60c0c19f849d00560ef404a81d9096a259406b80cf08fe11e4048855d19ba1ff407d816700921eb417b839c867f127416d802b077a0c0c04a897d0d9e0e7c048855d08590c0e16d802b0cba35542588303077e173c22d84090e46066c18786bf080a02bc19f8e7888b70efc22d45cf85b60c0c6aa84b10cba033c35f848f80921d7c3bd43bf860628f416d430385b6355425a84b30962197401582090606362436e88090a22173c204848f0e46066c204871f0c2205cc3748741067f0efc19f877e8c2310241b4809d00fa10dc208877e891f033c06b848f084a18c432a45cf8606116e16d865d0092116a247c2d10b9e069c24745cf812a0a9466e809106d10c0e16d865d02fe19cc181841380923162181c2db0056027403d8a551aaa12d404a830706d20a940a8406380c6198a16dcebd05b50b9e1a482e703490b6e18182db00920994325839c85b70c0c4c5801705b6136475e8d1103b2102400488190ab200e42ab824f03aa14dc2098b8c85b70c0c4c582db0392120216dcebd05b515963448d890ac90b6e181872b01be082416d84290946127430842db85b60c3a28dc4110ef50b6e181872b04120c1c322851b1b62362420482d105720b6c21984110871146e183864501be005c28d875900c5146e16880df002e10cc772851b082e0db40c64481838e13ea181c3031316239c39581c70e82037c00b8ee4869700744504303802e173c31086310606136424043038b9e18c415d89ab01be0e7c34889650e56262c18181cb084e))) (q (q (ReplayFast.packedGroup 6 0x1d944bd8ecf00d906ae4b381ab02f20da21f7c4d50a22258a1eacbd916a20a34609434985f62f8207dc34901f50e1e3ab8d7286eb1a1443e41dd8a821d7c0ee864705ce019a185c6a5054e0dd213acd4b10cd06b626a831d0b4d055618d854f0aa2164423f852d016a16646b48d4b114a06b440b81e502aa09d41828da30d0e16ec1854365901e3be21abcebd01110d5618e868d0ab50c7629a89d285cb083457c42b18a4e3644036426d8d062152134c5fb10f909960248bde84c336e4685825684b73af40364259842e34fa05dc97f007a001405d816f04e5090610a8010825b133c31483f7025a0d52007c365001e148a111c1a50b4e38840c541ed80860eca0f4c98d111506fe36785170a3a0c720b3cd6b02af004c21a414b97821d220a3c5d50b01051635281be825b19dc335848b108d03c6691826c8113085c12d407380d601b2009c6d301e201cc00980890c52176c2ea83ba811303c40398475011102ce68b8d60802711d403980f10026022636986891ac2344c08d4013825a01cc00b8ae51ba621e40a3843108ea1294044814500a602cc3ae80f10da6004c0b3833b1a5a30ec2db8edb05a207d4036412d828e374c039843108ea12940448017028a014c059812d0eba03c4369818903060f0433681ab02963cec13285b702ae0b4430288e11db5055e009859f00de2cdc35a806d000a1e520a3c4751ba612940448073002e0514059812d01e21b4c211883f0bb2051c795818903060f0433681ab053a26840ab82230b3d055e039875d011211d46e984a507da24042b385e101e220fc09686d30ff606943368d3112c207a43ee414780e61784078883f0da6014c3d782d500da36442cf40b381663cac6e98073016615c418d80f10112129436984750312060c33681a9028e113c2b8831b0916193c2cf82650846088a0a3c3570b3d0516004800d15ce2b52081c10315ce0a02096c0f10da611d43228888820726240c440b381e211d4348830500e60c6c6c4824703da1b4c3448d5f0eba3af46ab81d309a607443d784b1000a0cec21c40739d7a022423a8dd3094a02cc0c181450296051c0d581a9027e062417a863d00e60e6c07886d3020610a421382e5078a3624282836502ae0902081c08908ea374c25280b3030605140a581ab031218f4039839b01e21b4c081842302ce07b4667886904b219b409683ef0e2d09660d581a90dba1112096c66d0b6e0fbc5aa887f025908c63ea883510e609a44384103811211d46e984a50166060c0a381ab035218f41e0807301e21b4c118872904b212dc25d85730c82234c4d0860702060ac446384590ae615144f28a390871040e04484751ba612940598183035201cc1cd80f11b720aa41c081031ad21c5c40d4259811211d46e984a50166060c0a2814b0352062431e83c100e60e6c07881ed199e055c38b881b05a20b5412c81e91275096636989250dc612d44b64231811211d46e984a50166060c0a2814b035606a409f818905ea18f4039839b01e21b4c0b383c503da333c0ab82410e1201bc118836d0871090634486b10c6e226c43288410e361f9a118c01309ba23620abc2610d2504b644d8841113a09a43f340b39e5601cc1188dd3073603c404486d308ea1a4436e8d890d120c140ab81690c8618fc573812d12da130429180b306de22bc763875e81670e0401580b28463374c1cd80f10da611d40298de5005a1b746c486890846278c04c8ae50d66116c096844a80e73af403941ed8112374c25284750285059e25b84b31c421b8a0a1c6df048101ce044847500e603c43488f2b031101ce6e983a500e602246e984a5028605a40ab80cf01aa10f40f682d51e56059a0f6c6330425050e6e98089094a11d40f6818280e702246e984a508ea050c118818302ae01cc01088c103f10086252802101aa2352039cec700e508c60b487a903db06a40f682f88287374c0a183a4830f1a240c386410c7e16020abc0f10da611d43598f2b0d11050e0a184290e51050e182808908ea21a40a181a7029605143948427078a1ac479d861b056a16a20a1c08908ea374c25281830122033c66f80f10da63cac6aa88c10d121f940c384b50d66190c2ae845281e303c401c83d5011211d46e984a51d52060c11884d903b200141d787d91c3237440ab80f10d0619c418281430da6234c0248259042e1f043bd425989b2224c12c8203041a231427e872884b3096410e8387120d0906120818288a7129421884790812391c06780f882af03c41ea81431ba6129423a8bc5196205a44c583a481e33af41ea83af0aa20f543388dd30b221b4c2a7868302ae30ec04484a508ea07542eb8dd901e2060c0d480e908a503c66e983d50ce21b4c2a785910aa2005c2eb81d51bb21a0c0ab8c3b01122b9c078845393d610c21eac475011206167548188828702246e984a508ea050c0c281ab031225841cd802b10ed050e6e9839b0eba055c61d80890da611d417a83050ce21a0c01c83d5035206ac0a2823107de050c21184d712d9050e01c8dd507921ac444d87e710ca225c0a1884087df1a4c477857b123236e21eac4a51e59055e0448dd3094a11d429b8ccf1e59022677e8088817b13642ab408999d2022405e81038da6397469583051add02f60248ea51c120fbc0818dd307061b4c23a84930ca61a4436e868902f2) (ReplayFast.packedGroup 6 0x170614287fc8b770a14457401d850a00721afc28506bd007e142801e8b670a1439645b1850a18220eac28503a916be14287788b5b0a142eb443d850a10f20c6c2850319169e1428708847f0a1411f44c1850a13022d2c285124d0256142809488af0a1422b459b850a1f0226fc28509bd162614288f48b0f0a144a74573850a26a22b3c2850d6d000e14280028ac30a143124555850a18622a4c2850b4d14c614285308a0f0a1428344c5850a131214ec28505391246142849089170a142454461850a11822a2c2850e810fc614283f086670a1419940f9850a03e2139c28504e5150e14287948a830a1469941d7850a075a0dac285036906c614281b0834b0a140d240eb850a03aa246c2851075091e1428d15048e2492039c63300e50f1e1e3828516821232297c1c11bd913a6106811a85172a940998b5e85130a24145825689870a1426141b78d5a06da22fcbcd0a120e4422f41ad850a06b43d9440f90e61f544eb884887d70d5c2d0435986ae369a14cc29910910c3614283f10406087214ac3a104c60e02100c5a11981022e0fb87af009207dc100808b1aae2c62045c20103ee022c6e88c3481170d64045820103ee374420781f703a6255470f82010e4e2262100c20103ee2b7c1a88b96840307dc1008e1f154d080655183eb005608041868aa5052a16b42d58a95154208ec54386bb06b3090c1ac430d83ee374214acaa30a5e1f241f5802b040207dc5408adf15360f842748d5d0e660c3454381d3051a2a54393829506b114be0fb89548a5b16e42f28d8f1d090896112866489c73af43bd431f863e348427142cf80922fa2124c249059d14ae75e8c588a472fa4614829316ad139e61284e7182914461068d3a8a0b0ee402480cd019e355c75e820d18b10ee60158b37019a355c1dbcd5509a60a14120821c86330a1412a83b885af15c4512426384c60eaa142cebd050a01241db831905ae01bc024851112810b5e024850513320a1428182d68a2301242828999052626da282ca3900920a141db831986a2236a142c0490a0a250418c8511050a265a288ceab136e0a4c2888998850b144414289988a23085c768450588fa0c6602489b085af0c6475282d680e7005c03940c188220302280c4d51b1e169a254c41111f9102e05485ed0f5d0fde20583f70bb22592205c3fb07610fde31684a887bb0fdc2cd43b588160ed20d5c47708de170a069c1ab01a50c7e1ee831e817706ac05d42e98d660ba222ac1ab08a90a5e0d5829688271b4c20944ad8db212b2185c6b5061513ae0e184ea89af005c31344cb8dda1942264c5d10b5d130635a87d0891f133c3be447f8a662652179c52b05e511e60e388ca88eb24142a444638976266a174c5c105d1114e00b862719de36542aa444f8bba36c2209c643127d0fe61ab85a4875f0f4453c42cd80220b320aec07b0eed05660ae85b3164e05645b4422b8a7208ac0038e1683d71d4c0f54367815a2032089c6cf022620a20d9c66d0cf206ca1aac8710d8a21d2198c6d30a0e129a18bc3b304390b9626982e484f334c40da425780922d820e7c20b0f5d05361988427074103a64ff85d30ab6106c29b82571ad21c0a03ac0750bad00de10a83f506ae104a005cebd0a9e1544005844f0da20d5c22980370d0e002c2a78551089e11c433786810b220fe4368881d178210cc2eb89cf13ce0a544a3400b806e11dc2388ea9002e002c2c8856f00921e8c3e3400b806e11dc238866f0d0e15442a786d106ae005c2d2881d074605540748317029a150c00540e980920bec201839c806f073c754835708c600dc0748efd031103a636885510a9e19c440e82d11bb20ebc0d24037839e00dc18c83170d660b441838730806f0d5c368827908c6169400b80370746027c1ab86d108c6169400b80370746073c1aa836f127a03a4338806303a903a63468643039a03a477e840886ab0d5c13c8463006e15442a7835503d73764219403786ae1b4413c84630b4a073c2a8854f0732004c211803703d60d546ec82d086ab15442a786d106ce0c1c280835488c7164422dc56f08b3012438742798412073e2a8854f08b216440e786450ce2113c7548df71c32062403682790691073e2a786d106ae073c49282030e0d073e2a8854f0da211642c883570d1a3bf40e78c9288b3153c2a8844f0da20d5c229c8910b4a15bc387444f9bb2177450a434980922f041a441cf83b623a43438671039e1faa225c1a90342060a1aac92506a910e64b2808887ff0ffc4fa8115002624b20f9c1af056a07ca1edc5c507010e5e36a84fc86370a0c50b816f02c637dc258847d1d7a06ac18d848f01d50c6e0d581af07b50b3e5eb8c05050e2f820bdc17b0d210a0e0d580bb076509961d58803191109263e28283052209920d5c397011633a446884391d4a0c6c0d582490e2e0b3a124c1ab12ce022c67488d11d4a0c6422588c104920aec16bc6b91781092612482cf936e265c145899c84930edc12489c713760d44167821511bd06ae0458ce911a206aa124c3b70d661aac34682d70492197c3308efd14bd0b5e4fb89cf06a20b3c10a88e4849309241458992849323a418b831b04920b5c419444b99d20edc21c8ea5118226b418c8a4d06a223e43d780d5042a28fc4ee86b90b0d10e635e86ab08721116754859e88730d5c47481db0632)) (q (ReplayFast.packedGroup 6 0xea466082ce829b045c06980e10156046c0ea85f70bea13643ec88c482371b3c0c3411781c21a4406980491dfa0a3a070c0ab022e0384368857107f1038608b811b0f7203840008013198205340aa874f12dd05560248bfb184e090c589414d80562b9c754838d1b3e263412e411b88de1c746b48782822f03840558001002635b41d0815501c503860008013022e0b5c0c681770ce619fc2378013074235a46a588b1114a107c07041178cfe1a1c0be830501a600040098d191c763304024852281f30a4c5f440e5831a209c44540e386ae07a2069c0ab042e045c36880d31d5207a4415859e81a7039408b86d10156085c069811b0b3e1f4c02486dd08ee03e411380e28237082410b80010026002c2c883a3013e10aa08bc00100260eac07240e39d7a038c43487ad03c611940d583e107a903960558217042a0dc2069c0ab0002004c0698ebd042a383c26c82091c2e0014024826501561b3c009854f001610b407286af0ade16442cd877e81cb1b3c1fc814d0b11034e3198ebd0d9e03e405580010026085407286dd1d0a034a07cc645097d039602480ab059609ec23b846f042a188407c851b01c903e623b80e30002004c3d682f703fe06341318c5881cb0f142be83c281c702ac10a8efd00e203940718d6b12461f343228641045a08ba072cefd02ce038e23e8efd02fa1b74000801311163af4069c04904c902ae4aa811b01560c1406986cf0cfa01246ab81d103a6001c259822d08ca078c14982d51035034e0248ebd03a2074c00484b501a611bc23b83c9067d034e0e8800901560c140e984b50502001c259822d096200146e88d5701a60124000801307821b746c4859f0572150c6b48cc1074e16f2070c30501ca0944200816d0d11034e431808b8116207a055cdd1131a02ac6ab882504be09740e881d3000e12cc162822d05fa151c67540ab9aae387411740938002004c1d5409190fe228c6c3400181563cac07080d3000202ac0678091012603540e386910dba0c140b485bb01c6094c6aa8d571b9212c449c88aa81c7035466e828481c33aa405540d3800202ac23b80930122033c1ec816a8157071c00984fb0156034c0be847700021ebc068818081a7012406989530002004c3db40d3802600043b287af00be071c17680d1015628e41998061022e0c141d08efd01a6089c1058d4a81a7206c59b872902ea113a055c0ab0ac6239a055c477038e004c27d87650f5e018402f83e30d0a19fc12085288003071c00088d701be03842e58273015e3af4055818312ae19fc339859b019502ae0e3800101c202a421080df00c2235c1398cc719d602b424d8437053a01241108ba680e305e40bd40018002024c1bd80cd015601c43a186eb00922a72038c00101560dec038833b09fe0ee2038c001019a01c2065c049173500060e3840501c6017c04880930a82385406980130002032c23b842c8003071c20280e3012210dc1bd85ed01f224041b0805f0126150419c876502fe0fbc0248c2709ce308c60f8c211e560004614437b838e0dea21bc1c7002610fc21b837b815e1014071846702d205fc02f80af0122024c0e385ed0a8203e41bd8cf70881119e02f80af0122024c0e380d31c2a1504065837b08de1106694854d096e3ab221bc013086d10fe07080af086d0fbe0e38ea90fb203821b7c36f01d50f46334850086ef14c42ad42e9899e13cc314852106ae0dda126c3ed095100a6025800d0052058c0b7824c832f065c40a82e8832f362c0cb42e987de19a40eb4197902a133c6ed81970979035e26780d70e9e173c0eb8dda836b0ddc267862903330d5c29041978a6a075a06bc591103102162cb84cd09021d3c40c8535036901d62d680750882191c21f84ff01ad020647f836b010202141e883a083231ab417482b481af3b6c06b40698912219c241886f090e21ac242886d00d21a7c34e8191032e066434b80490c1221c42c6887500261fcc2118869020e04d43ea839b08cd04d602c852f1bc204d2304c48910ce120c437848710d6121443680690322065c0cc8049002e1b641cc87d50846243402c852f10d21fcc378810716f91636329848310de121c43580690092109c439858d0a121e4c3d285cd0c19181e2d9887c88c3005c0a4c8bb09f2214a001c003066e11840a48d508be71a8c467400380060ce22f7c0030dd515761e98b54898b018459b4181838e385406a818087bf18b414243d98aba3a6a1e9c1051009008e26280230052036a1e8c4a508790b3619c8337001a3cec73b425787b20b345ac83d104ad0ebe6a98257075e29ea166c3d907a60f7c6164285850a0b32280c2850a01077614281dc80eb0a1403a4331850a0cc213cc28504f10fbe14283ee813f0a1404f40e5850a0392111c28504450906142824085c30a14170412d850a04b2010c2850041003e142800e821b0a140864011850a004219ec2850679020e142808281f70a1407d4031850a00c206bc28501ad17a614288a68bcb0a142f4427d850a09f228fc2850a3d018e142806285cf0a1417345df850a25c22ecc28511690f9614283e484d70a141354415850a10520c0c28503011456142851485e70a1417944af850a12ba2ebc285123d05ae142816a849b0a1412645d1850a22fa07bc28501ed05b6142816c88f30a1423c45cf850a183a2e2c2851059) (ReplayFast.packedGroup 6 0x360068ea90daa005c214842504c636e42cf8e851b5e01ca006cea9002e3794018800d012e37cc6708e850daa003405581a50012384438280670b3e1d7c28c86331d2e191c036810105ce2542018c0471bca1b5467080ab034a37cc02583570a26146437586331d2a1d7c036803103ba2542025c6d5008e338422240479bca005c754804b008e010c02688590b7605ac036804d00861b54316869101c2109c02740e1885a12941cc8153000502ae35685f90679025635a8f4901fa0e842ca408986ae005c0a18316810711c43d1407f861206dc4674055802e285a01dc5db0baa359c440401d89ba00742dc8645050200240008067080601fa00ec01d08063cac06f401d8076000402a801d033a067c04a800100ce3c2c33b8049011101fe12c83f7077d01561ee868e807700740ce80010b7219a426b82f106520a0200ec001002e16e401d80550cea19a426b801d0a2a263c00b8556809f013c1d040558b7200ec000806700920154041807f0a0a23742e28df705a20a9c18c867701130dcc3f9408381060b6202acd55045d00ee1b380ad0545007637680af01f5006e024814880033cac02980490112000467f80ab0b720b7434286790d06006c02a80e119ee024472e80c307a617842ee801d0076039440582c710360a9c06986ed06bd00ee14d85b905ba2c6c57b8b0f1ab61ccc38681d9080e387c003800901be29940fb836312623cec1b581330076177c59140e582b62ea411d8c3081c301542dc86790cda03fc1f682f30a7613742038e1f07620c3430b40558b720b743428dbf00aa0fb42e140558b720b743428dbf0112000467f8683015619e433680e10bc2177459b800900aa1fec39480d310361bb416a87bd01be383c1d080010396159c3f040e181221572044c0e501561a0c033830704ee038475e86790cda16e426e84071c3e0c3404483a50dda034c13c84c0811302241dd40e580ce0c1c07080ab0cf2177c2dc84dd0dda363c1d240e18d063af403e84dd03b200240708055080e012440d8e0f18b1038626e84071d7a0124394862918b102ae2dc8122812712940e6407d80ce026a00ec6790cda080c157801d124901c61b6833680cf01c470f806680e3019c03886810d063a940c24071802621bc0338f2b009201c4055807d01ca024c07080670bba17845fd8ebd080e169c62c40e580021fb2034c0690625038617a893681a719e433681a480e301c41ab888a815701f403880671e56137449b86790cda088a03ec07100ce19dc335847709ba088a038c0710002004c03e80ab0b260e9a055c0d30156251403e80710092019c000801301c2177474087290232383c40d40e18092133c21c8cc11d4a101c10b8b57153e04cc5f440d3815601c42778067099e1abc35386b501a61774123849081a7019c055807d00e2034c2678cbc81a70a7c0bc804900ce00045738129187616dc07040ab80ce01c4795868509de133c35a822f042e083429e82fd028e0f9c5e0407d80ce01c42678dab0ade20f2038c0671d4a019c03e80710b721374376407180ce01c4069807d0aee36ac2bd86b509ba101c0ec80050156150c78e40d38eb61a141e040ab80e201f42bd85770d6a019c069821d0d0a1d6c2a1407d80ce3cac055807d01a7019c26e8ea500921abc35386b5128a0f040378b37061a08740028007001225ac79d82b50a8615d40898bc1103502ae35a806700e202ac4a280d30bba0b447528209166e0f0400488cc81a702ac03380d3166e001c072863b1875039602480090b6e3a94070c09110d1034e7538066815701c403ec013000201f4033868502aa0b5c1d3822f09ba089c1128cea80fb0e0c10040719e56019e024806700e205f423b80d310ba0922038c06700020384038871701a6004c6b688030a4501c606980ab0f3a019c23b815680cf01c407080d301560004033807d0d22362436e811b060a039413d87171782224a03ecebd01c201c408b806701a602ac0008013009201f433e86711c2e386413d8005061a224c0fa885300da22ec1c883ab0b7901f6038818480cf01c4070807d1d7a045c0248066822f38241828e610311019e0388cab00fa136407080d31d52385c0c483c1000a002433e806713d6049c14084bb0fb613a427e87d7022d049e655841d0fae224a033c7971a160ad403385ff0a6e059a08bc0d300262f8c5f68bf316162d3444985c90f2e1ccc4f58beb0ea20ed4217407d80e2038406980ab00021a446c486dd02363af418280e5044e1c5c65581171aaa230401584b500fa2f8c5f68bf3169a2fbc1468bd50f2e2fac52985ab063e2f9a03ec02b029a342c15a87e90fae049c03e840902cf30ec1e5414d8f2e27ac3eb411799560f0440d87d712920ad2038cefd0d220c1403880010156034c08d80e1022e1c5c11381498e52206a0a1c0430439045e05586d106ae045c77e859e822f3bf436e40e181c2034c05581170d6a1a9c36e85710aea1f3c0b381491c62184c0f0814313060aca0a4c11701a601242bd85710002004c0a48bc105ae33045f441498abe13ac5568503075233040a48be8822f0384055814d022e05a46af8d1482d30384069814d022e1b440b380ab0f3a004c005849503ca16c421741678c8a13920a6c0e101a602ac71981e11b12179c1828494822f034c0008013022e0c140a68bc11b8e)))) (q (q (ReplayFast.packedGroup 6 0x141c26c80170aae14dc3a7802d1e8e135c75484071c2e00140308605067a04c2030cbc1197e02ac57089a501b90146337867b005a00a43408aad0e5100b600b84cd1032048a014c67b0cde00b401484cd023500a6014849d005211c46ea867b0cde31142ce85611d5a25a42508417066214c42b780bc805300a433d866f1e8e31142ce856112d2014401484d900721d3c40c85570a0e14dc05884ca80a300a4016867b0cde15442a7889100a215bc2d6842b07ea31142ce8457066a3ab2028c38517d100a602885910aa21a1c2a785070ea600a41d0802d085611ac452822b02bd01461d0803900a2136437640518a0e0eac0168435086608f423583f5082e07e44da827f0b5d00b6016805100c101be08a873501c9018633d8681155a21f41348cbf012e3b8c23583f500c20124628406191e231141d589b501b20f92028c68108e23754016887d00a21274478859c805b19bc016805f8b1e0252016c02d0985014624e8c448037083c3604001802e21c43d78e19000228e4024801b17e2005c3c88c2707420f5c43785a90b16008e26388348037005c47680670f221ebc028834b0fe621bc08286cd0c3a24cc2d4811d0fc61ca2000ca3900361ebc030800112422372000c0010f5e01bc70a806100460c8c67481c88047000445687ff00de1ebc3b2805f00c201ec39484270852008c74d810080f701241198b2c80031ebc0378e150002072c02f806101aa033423c84e11d7a01ec51e84a70dae2cdc11f407b80de035475e87af019a1d9402f81cb003601ec0998479052e38540a988a9114a2424065406f80020c3c10787af00c2072c00d806f00f3216c1cf406f895606c408880ef035202b42f4401b80023864037801b061e08ba00dc06f0f5e017c030807901a2006c011849d0201006e03784291c32006a03cc06f1c3208bc0e5806f115a102c03c8e2701521ebc3b28e150ffe000402f8061061202741f9849f08d2012406182df0b362e6a061ce270ffe01240e587af1a921d9403080170c72147c2088b9a813b072c25388e70d46331c467407988e6391a037c0010f5e072c02f80d5019a01bc03c84730dd2129c07080f70be501e606a80cd0002072c3b287af00c2083c187809d00f2063c75e843d068d01be06680d500021ebc3b28e1900be008c06186d7028a0c3c0374145819a11e421840c39c4e033401180d500021ebc3b281cb1c32017c0308cdb147a0ef403784690dd211e407b82eb034617441a3406f802e083c1cf8583102500063d787651c32017c03080670da601bc18386450eae05141b480010af211c40618777028e12d40a8820b151209a421841478dca1eba061ce190da6019c3d78061028a051c3f98049020a030a0a2c0670da638640ae81450af2101c25988dd1971051626287ae80df1b4c0a4806f00ce38643b287af028a1a2c4c6887d0c8a08a44ea834882931ebc0308e190292019c369814700be1d941c3840709ba0c0c0a2887d00920bec40887d706890526191832509b60c0a0a3c1cb022a06c406888c8828715642fd85b304d104ce2f680cd01ed04ae0cb87550baa178a075c16502e203aa02ec05d0f8504a625b84b301fd049e29f80fe8247130c08dc3f101fd046636789e2822f18cc1ab82d4822720e4164410f88523792080c1c715a903fe0cc852481fb06243f940fb8cea0692076c1eb034903960248b4c80ab2b7c158400d82b21fca003c729000e003425d84b90576039436a84b5138608442aa8a4508b2122a006c00d000e019c4ff400d800e0aec07280ed0b22003475480fb00ce06b435685fb1c32087426c8e1708360014004862b105e07d2006cefd000f039436a859f1b4e0aec49a80fb000e137420381d900aa0872003c70501ca0aec49a86d50b3e15ac73f85a1001a03ec03380fd07ce14b420e8df703b21d6c003896b00fd03f615d80e509ba24d207dc2bb01ca019c16486d501f639fc38289351b4e167c3c5856b029e04aa07dc2bb05921b5407280670f1617ec41187bf0f6503961ab82c481c3071c70386e90312043c4d1407d8242070402c807c818b081c0ed85b4801f110c00740979b9e153c2a884b907a220a204acd17098501f61c4832c80e73764283404f89ae3722025c017191601cc025804f0eca0eda039c01705c9012e00b804b00620e843b2872b131615140dc836d0c663af40248c5b00620e0c2af86b50a06005c0398460804704540e3802280e70b9415b4055800a099a027c0170f6100c600b87b1002e00c4025c4d3107900c60188017005a01240e5839b0eca127421484270dba012c28e804f0352033c12a822f1bee0312027c04907360be4094886906220f3c2268ed88097005c00c832f015a011e43485c1079d00c600b877109a20c82016c6a70d6a14c465d400d802e003401685fd00620d5c1094031802e00342fe80310c6601243bd802d805a37945298099085201dc14a4031802e003436a8031008e00b46f283fb013210a404a8634808f005c2fe8ae500da217c36a8ea90b3e00c600b85fd15ce1b5428985191b5e164c261861f00da193402384af006207cc6db40478d5a06dc1a7403183de13242364029802e01f2006c0170daa00346748283005200c40b781630ace1abc023806d1b72394c20c836e808f3aa436a86330b3d00c602a800c805317dc055802910b1) (q (ReplayFast.packedGroup 6 0x1b5c023801903960e6c000801700aa000c02fc0f5078d000e2148869002a18b43488633084e1b5c37c80030089015600c80fc808f00640e58001193d0066024801900aa005c4ac800109c60e6c02a8e5301150066024805f0032140c0878055073600040238a6e803301541cd8001009200645f780479d7a0b8a00cc04900be015406781cb002e006475e849d084e0034214804680bf005c02a8527073600040248ebd0ef603846284055817600044a18511073602ec0008039843a394c180401d80b2007201bc2bd0fe100367078099006e005c0958629036a13bc26781270eca04a425c812d09ea13c4174892f0f0a00e41c1800d07363804211848f05660492006c62905d206d42778129097204b401b8765002e0264497878500720fb41ae84cf136a10cc39d89a71782069c0868cf71a52003201cc01700a61e3c08884330e76052a01bc099036a12e41ae8037036a13bc3148129097204b404d80fc806f06d431480670f0900b627a806c800b015427a802d000a00e4054856b00c100b602f802c800b0d5c0248055006e1b440028d9109a2018c2d1400586ae012402a84f5006e005c28c8d170e7e130c2b881f100c6027400283270ade020a031c3570b8e087c54e40619a2e075a02ac0550c66086c01b80150da2168c2b680ff09a201242b5803901e21b7452080370da2168c00b856b0ada00e436e8cfd013a2a7404180c1067d01561ab806100be1ebc02a4061806e1b442d1856b0ada00e436e87650e9601b201cc8b9015100de01b8ebd06ae1ebc08b806c806f00dc1ab87ca806f164c04a402199d23a9c1d7401d838a0e4c56380d30c3900560108067046a008403385d313fe007426c8efd002a076418e8d8f001200dc2cc8039034a0624185807e8073007401b859909b20764004802100ce174c4ff8d8f063a374410a85730616012400e85990042019c6e8835700fe1b6c0a94037803a005401080670ba613646c78dd1006e00e41fc403789b23bf400e856f149637441ab8dbd0042019c2ad85371d06112c6e8801d006e10d201cc04901ed000e48580028043012400e80611ba2002c434801d00c215442a78dd10016375436880390b22008408a8357062201cc2f5406180920074107830f1ba20d5c03d403986ae116c1fc40218316018200ec01d007201240108039003a0eaa027c39d03fa09bc11b83e8807301dc26a8039003a0e84057843b0b9e16cc40c8063070100e605d800101bd00ae17a80750d19007626c802b01ae1564369805300720074229881902b237440a685570a6e0df4027874f063a069400982fb0bca0b4421182ab05520b3400088fa81af00ac03bc2411ba100ae2ab855900261b4c776803900ee0e9408d846305f635a438b8bd701ae3bf401540d79ba2035c03dc21502a101de01c85590026026c03b868107fe03f203bc55900721d3c18e8dd1104237540248e0f042a316201cc5590aae206436986870a6e00e43c784a7034201243898076807305246e88241029215642ab85370d0e004c7768039074a0c1c6b48dcb0e2e056c6ea807b10d1056e2ab85370ab21a1c0a48013060e372c77686d3049e00e421483070a6214dc168898f0c0a1c041b483cb03520f6c509833c82b3173c26f407585f6191410740738b320e84751847b0aa2153c03980750855055e320863f0b0205d20aac6cf037e2612039c5510a9e01ca07bc6d901ed054e0d181519d7a0e720a7c5d9061d05361ab812a82931a0c2ad85330d0618044a54147896612ec29b8378828b062400640eb81d625fa099c049165903be71f8e7081ab0b0c2f840d3832a33ea04cc629036a1e1427884ef01a501de1c7809c80570a240ff40219006027200ac01701360124015801701de0084099831b00ce076479581d11d5212d46b08ae7135e02643c38077028a05fc0b988cf0b76035400a414592e6068c14081fe81df04cc38540219d7a3cac35780210ae2058447b8e6900ce012409980170636068c1cf8c0505262f8451c839c80433aa40158017150a04cc0104015802a25d415682a50439008600b8ae50b4201243538315004203ba099c3571a7501562698e0f00a9035606a85fc821b067c08641198bba0462038c4f700e103261c980c880c71ad4031410d835e0432098c4150919046e29c847e8207131c5e04015802a040a053c049014d04461c183851aca200a07ec04906e603f2080c067000e156207dc871072a1f5207cc049074203de1c2809c81e70eac04e40ef8e8e3162070c9150581037636a8dbd062903662fd8ddc81a30e0c401895b0f45033626c85cf04da1a0c24b85488187019c3f940bb9aae3cac12040ab80920272054c4cf01fd027675e809d017602ac612409d813a02a45ab409d8eca30947528c2901860ff404e40c38eca3a946148c2512ca02763d7821517d202741438bda81571d9454e84d309e606d40558df716ad02ee4268c08813b02a45ab80f3013a0f34461409d981202a45ab80f3004a2fa46b18dff1686308461185ab013a33343cf87390b922c4c18d80bb0dd102a605487ae81571d9461480ab017b2a74058c4d309e603fa055c63301f102a610a8be9004a2cdc1498c28813b196c70b8c2680f70f346558d81079d018633480fa80a3019c34386811b4a0124147402d899a03fa014c66f0cf600a4343868100a2) (ReplayFast.packedGroup 6 0x1c059406b800e0d62034c007095901960e0813480c701640644061800e012a02fc869089229fc1a8835308e9012e02480018002012a02ec00101f5010e00080a68083000406e403f800208c201ec001012500de000840e806b00041c7401b8002017200cc001121d005e0008adc802300041d240038faa000602480110002000c29540118032000400b801112b1006600b801b0f223af402481cb0002000c00c84270e46066c1358a9c803300645e080350162006c000834c806b012400080031539009e0848868804b021c2238e5c8017009459b8027004a0004032805f00c2002c024806b043212746178807006e010c60c81cf173213b45f78c37006a07dc607803f03be1c4439c803c807f0a6c5e0403d8c4617245ae831b163100de0128001009201ac10c800b039e201c4c880d90b522fba005c0490002201c0128065008626440e7806d17ca002c06c85a8801701240008807006e012c012800100ca010c036804900e2305c4038be5183a182c02f803d007e128c252800b09b2306c5e081910cb61a24447400b804a00040328043100e01240368be51782073c012800100ca010c403804900da2f940398071183a01ac01b860b00c6086402f8041094a09cc09f8069094600f41c0800b0a6e159416d8c1a80d300040128065008601240e7880717ca182c02f838300d22a2443d807d110901a64228831109634043a68857038201a2039c025000201940218807009201b45f28001100e0094032803f039e1ad46f3407180be01240008807006e1274025406d868601240008807004a01940358027043200fc021803d17c6304c1498291040a03ac5fa406380022252030c001100e012401b804a80bf00040358219004a01940218027019501560038e8480a72b4c3ba86f301dd013e003894c809b001c354404b900603ca022c0030755006602280190092000400180bc8033006402285170092000400186e1008a005c0cf804785ca281200cc0191a76011200cc0010031011602480010006316201dc007145500e60038934806f005c03583571322009c0038025039e39fc0448ddd0b5204ca018c0070ab100b600385a08053001c1ab87ba803f0e0c1f58007802a3af401486d9000e13341ab858f02461ebc016831c800f3af400f8383000e032a014c0310ba6005c00f800701a227fc1ad8383070a051c2c2856f06fe02dc1b28e651d7a005401481f5072e320a018c01f0706001c1c2856f002e03441b281470aa21b4432180ec8053005c1d9806c803f38640248ebd000e286c04e400b9322180a003c017002a001c7298ebd03da01b2003c007039e001c3d78357002e010c00a8316800f00546e88357043a13646dc84170016001c2cc8376800f3af46e88015003e0d5c0058979041e001c2ce401f9ba20d5c26c8db9082e15bc00580151d7a156c07485310b32053c080859c801700542a88ebd003e15bc005806d009a1cf422b400b803e15bc2a8801500861ebc1ab800b08ae025c39e809f0861007e75e86d1002e0054729806d13be010c3d785fd012e393c2d2800b0b36245477b866f0cd210440a286b1057d006e00180aa8033037c001c00310de006c033803100361b3c00f801908a215e43f9845d005500661a580310052070c024801b003e0e0c24c876f0e3200dc17a807505fe248c4408dab00761fd400c87ef0472092a01bc34b0d9a00a401885fb0386012400d801f070600e432181191102045439a855f073e13e4281803706ea1fcc15d813680730e0c0e1834b005200c42fd804900363af40018001006e369403c818d0abe13e4281847b1b4a109403887e0806f006c367801f1d7a00042bc85dd001a33fc39a8b8916f20d4453d4031802e21c40e180490e52117c4394029870600a414c887280571774434402980020f7c01585a90052006a015c01b003e04640158383002e019c15e80371176214417f81408057006c2ee86cf003e019c2bc8da510b60392014c06700dd006e0248003003621bc15d80030706005c2d483d7058a1ca447688710bf6079c2c580291069006e75e8003000200ac39584fb0342071c35f801b041e383c1ce402b803e005c05d88ed17e100a600f8001015a38c4309828b08aa036a008c00d0021007e0428001002a00a426c8df7043a007c26b8ebd002e012475480150ef6013c04082611a2203341774029802a005c02480291002050c3c54029800200540248ebd18a1007e00f80031dc610b40188017125e18bc02584c30a62012c26680151d7a000400b85530d42161c014806703aa055c54484f300561e2c4f9403180063b8c00f80170ab2005400b8606803f000c21a40198b160e2c41b4003803e00e40188003084e147428b86d71d7a012424e800d098610a432388690bae0f3a001c0190002262c0e5839b007217bc75e800300921ca462d40398736000400f80030071007e162800300020124475881e8007000400180110946011c1cd8017003e108c13e401f808e0e6c00080030022005c251801f07fe014c316849d001a00640248d5905f21dec0d980fc80070b5436b80470736005c24e8427085218b40018ce9064600241e3804904ae21a2001c2d50c5a10a424e80470736000400180450092227a022c6330c5a10a421386d70396005c08a816505c2017c022886880070b542148427093a))) (q (q (ReplayFast.packedGroup 5 0x17400f4015803621c402e801710e60b2400a401b8002109c000800300161814097881f10e6006c00ec06910cd006e28782c900b6012405283890a5e1bc438a80c4801b0004213801b003a003400fc87110e6002c0018049007e002415d899e801b000400d801d001a21a4439800303820124014886700b21ed437886fb02710076000800300ba00a4446401b8002006c40f8873001a21a400988750d86143c09e401580060124004400b8002109c0018001001601640e0801310ea212443986c30b9a0352005c00d10d2002c3f98003002a20d40518849009200aa005c01d10e2007c005401d8afe01742bf8015003a00fc0038002803b1fcc0018015106a028c424801d005a10a4000402d8fe60124434802b823e041c032401d90ea212400088730846091443440158002002c00a88711092000c00b89c910e5005e2138000802b1b64035400d88460002005c84900021e2c005842705a5002e08f80030382006c09d86f70e4a000421387af10e62724150887103b6096a000c0490002003407c856f00aa002a006c00310de21cc1c98a830eea1bcc3b987610d960714024800b00b2014c29780e705762f0405080a310ce20d4327899f0af60114766808e8017000c43781c50092006c005839310e60b24029400b800621bc024800710ea0b1403140098a121b24004879b0f561852004c6f50dfe14bc0ca8db4800f012403380090d9e002c2138429001a0e0c01e849d000e1fe403e81210fea1fdc08a873500ca028405187ef0af604c412b4007801600341c18427000e01240048105002a0aec15e801700ca0474090884f008e09a200bc0a3002220d442484c705890056005800d00ce10a424e8427002e00240378015082636c4322886110d221ac085886c8017002c437400d800e012402e809c800f030c002803b000e01240058009005a00e4020804f07060aec42181bc80170124249886f00b2030c033872100c200240058005001a0aec026801c801b001401d800c803b0aec089400d872606f405188348017002c17a8193020a00743668869084a04644418887024236ec32c400b8012002c038800d00160854025800b001a002400a8691037e019c6d289230606109c4b285bf00bd003600580090d9e05540ab80510d19002e005842912ca002c2148049001200340338798801b002c3d78067085204540248009093a0a3c3198c58801701240048061124601b40004009801a176c0ec802f0066002400580670fe600ac12687a6805700d40198049005e024401540358baa176c0398d8f0dda004401a80aa80e719ac2a44051802a0142038c00701c500a61cc802880db) (ReplayFast.packedGroup 4 0x4024800b10d601f400e400580060124005886b00fa219c004881f0002143c2858cd910e21b0c6de800510e9002600080030092003c00987f3002a00243b186f300b2017404680c68013003c000800b10d60034439840d075a002405f808f065600544388003009200fc03e89c910ce212405c857b0d2639747334009801a21cc00a88710002003c0018049033a005c4348c79007e0e0c00881030011005e005800d06810056005886b0002000c0248014801f002c435800100060124007801586ae36f403e8866801f003443988750d86002c435804910e200fc0fd850910ce131c01b400d8006002c4358001009201f4433802900ba0034424800f106a028c29786f10df616a4495400f8002000c024800b10d601f443386d70af600546dc86931cca005c3568429093a003c0128d68802f000c024800b10d601f443380151b7239942bd80b9000200a4438800710ea1b5c2a58031085212742528549098621a40988ebd12ba0064358401580060124005886b00fa09d2006c0030092002c435807d10ce008c00180010092002c435807d10ce00a402e8121014601942148026801700042138015001a1fcc0dd800b025e181400080030092016400b86d9005201ac4338835014a0e243da85690dde1c6402181db056e0aec0de4017802a)) (q (ReplayFast.packedGroup 2 0x144398007001a21c41aa8271106a02d40018049001621ac03e8867038200344388009103e0014439800706aa09c441a857b0172143400086d70f5e015c1bf800f08521274252813110d2008450c400f80060124005886b00fa219c0e0800d10e2002440f800510e6001c1aa8271106a0b946a5400d8006) (ReplayFast.packedGroup 0 0x6002440f81c10016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24932 : (runProg 6 (evenMask 217) (s24932,get4 s24932 0) p24932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h76 h82 h86 h88 h90 h96 h100 h102 h108
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4517 u32 32) u38 38) u96 96) u102 102)
  have u81 := (R (R (R (R Z4518 u32 32) u38 38) u96 96) u102 102)
  have u33 := (R (R (R (R Z4519 u32 32) u38 38) u96 96) u102 102)
  have u97 := (R (R (R (R Z4520 u32 32) u38 38) u96 96) u102 102)
  have u12 := (R (R (R (R (R Z5003 u32 32) u38 38) u76 76) u96 96) u102 102)
  have u22 := (R (R (R (R (R Z5364 u32 32) u38 38) u86 86) u96 96) u102 102)
  have u26 := (R (R (R (R (R Z5533 u32 32) u38 38) u90 90) u96 96) u102 102)
  have u36 := (R (R (R (R (R Z5708 u32 32) u38 38) u96 96) u100 100) u102 102)
  have good : Claims4 f s24932 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5147 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z980,Z6535,Z980,Z980⟩,⟨Z2179,(R Z7519 u88 88),Z2179,Z2179⟩,(R u127 Z3061 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z5737 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6765 u88 88),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2401,Z7732,Z2401,Z2401⟩,Z3220⟩,⟨⟨Z455,Z6020,Z455,Z455⟩,⟨(R u26 (R u22 Z1518 22) 26),Z6936,(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,Z2645,Z3451⟩,⟨⟨Z718,Z6304,Z718,Z718⟩,⟨Z2029,Z7142,Z2029,Z2029⟩,Z2871,Z3769⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5264 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1025 22),Z6568,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2241,(R Z7546 u88 88),Z2241,Z2241⟩,(R u108 Z3107 108)⟩,⟨⟨Z300,(R (R Z5802 u38 38) u102 102),Z300,Z300⟩,⟨Z1366,(R Z6800 u88 88),Z1366,Z1366⟩,⟨(R u108 Z2493 108),Z7766,(R u108 Z2493 108),(R u108 Z2493 108)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z6063,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6972,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,(R Z2694 u100 100),Z3564⟩,⟨⟨(R u79 Z744 79),(R Z6362 u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z7399 u88 88),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R Z2908 u88 88),Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5474 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1092 22),Z6640,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2329,Z7639,Z2329,Z2329⟩,(R u127 Z3152 127)⟩,⟨⟨Z369,Z5867,Z369,Z369⟩,⟨(R u12 Z1402 12),Z6837,(R u12 Z1402 12),(R u12 Z1402 12)⟩,(R u49 Z2542 49),Z3264⟩,⟨⟨(R u15 Z622 15),(R Z6114 u88 88),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1819 36),Z7007,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u113 Z2744 113),Z3666⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z6411,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2125,Z7442,Z2125,Z2125⟩,(R u113 Z2956 113),(R (R Z4757 u32 32) u96 96)⟩⟩,⟨⟨⟨Z179,(R (R (R (R Z5654 u32 32) u38 38) u96 96) u102 102),Z179,Z179⟩,⟨Z1181,Z6712,Z1181,Z1181⟩,⟨(R Z2370 u38 38),Z7685,(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3197⟩,⟨⟨(R Z403 u88 88),Z5980,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1481,Z6871,Z1481,Z1481⟩,Z2594,Z3323⟩,⟨⟨Z694,Z6167,Z694,Z694⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7094 u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u63 Z2808 63),Z3719⟩,⟨⟨Z948,Z6483,Z948,Z948⟩,⟨Z2156,(R Z7501 u88 88),Z2156,Z2156⟩,Z3008,(R (R Z4857 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5161 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z998 82),Z6544,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2187,(R Z7524 u88 88),Z2187,Z2187⟩,Z3071⟩,⟨⟨Z244,(R (R Z5747 u32 32) u96 96),Z244,Z244⟩,⟨(R u26 Z1294 26),Z6781,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7738,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3224⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z6028,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z6946 u88 88),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,(R u36 Z2664 36),Z3465⟩,⟨⟨Z722,Z6312,Z722,Z722⟩,⟨(R u36 Z2037 36),Z7167,(R u36 Z2037 36),(R u36 Z2037 36)⟩,Z2880,Z3794⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5281 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z6590,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u108 Z2280 108),(R Z7551 u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u108 Z3111 108)⟩,⟨⟨(R u79 Z328 79),(R (R Z5809 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1376,Z6818,Z1376,Z1376⟩,⟨(R u49 Z2510 49),Z7795,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z551 79),Z6080,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6979,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R Z2699 u100 100),Z3579⟩,⟨⟨(R u79 Z748 79),(R Z6376 u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2081 u100 100),(R Z7407 u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2912,Z3863⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z5599 u32 32) u38 38) u96 96) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1130,Z6668,Z1130,Z1130⟩,⟨Z2343,Z7645,Z2343,Z2343⟩,(R u127 Z3163 127)⟩,⟨⟨Z378,Z5915,Z378,Z378⟩,⟨(R u12 Z1414 12),Z6842,(R u12 Z1414 12),(R u12 Z1414 12)⟩,(R u49 Z2547 49),(R u63 Z3269 63)⟩,⟨⟨(R u79 Z647 79),Z6124,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u36 Z1825 36),(R Z7068 u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u22 Z2762 22),Z3684⟩,⟨⟨(R u79 Z788 79),Z6439,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2134 u97 97),Z7451,(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R u26 Z2972 26),Z4780⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R (R Z5718 u32 32) u38 38) u96 96) u102 102),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1192,Z6720,Z1192,Z1192⟩,⟨Z2378,Z7693,Z2378,Z2378⟩,Z3208⟩,⟨⟨(R u1 Z415 1),Z5990,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1492,Z6881,Z1492,Z1492⟩,(R u49 Z2598 49),Z3327⟩,⟨⟨Z705,Z6244,Z705,Z705⟩,⟨Z2002,Z7114,Z2002,Z2002⟩,(R u63 Z2826 63),Z3746⟩,⟨⟨Z952,Z6492,Z952,Z952⟩,⟨(R u108 Z2163 108),(R Z7505 u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R Z3015 u90 90),(R (R Z4871 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5174,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1005,Z6556,Z1005,Z1005⟩,⟨(R u108 Z2217 108),(R Z7529 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R Z3094 u44 44)⟩,⟨⟨Z275,(R (R Z5791 u38 38) u102 102),Z275,Z275⟩,⟨(R u26 Z1301 26),Z6790,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7751,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3228⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z6045 u88 88),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6950 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2669,Z3505⟩,⟨⟨(R u15 Z730 15),Z6340,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z2047 36),Z7296,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z2888,Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5441,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1078 22),Z6599,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z7562 u88 88),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u79 Z340 79),(R (R Z5813 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1388,Z6825,Z1388,Z1388⟩,⟨(R u113 Z2525 113),Z7840,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z562 u76 76),Z6092,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1808,Z6983,Z1808,Z1808⟩,(R u49 Z2719 49),Z3620⟩,⟨⟨(R u79 Z753 79),(R Z6390 u88 88),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2104 u33 33),Z7423,(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R u49 Z2932 49),Z3873⟩⟩,⟨⟨⟨Z141,(R (R Z5603 u32 32) u96 96),Z141,Z141⟩,⟨Z1167,Z6692,Z1167,Z1167⟩,⟨Z2348,Z7651,Z2348,Z2348⟩,Z3175⟩,⟨⟨Z386,Z5954,Z386,Z386⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6847,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,(R u113 Z2570 113),(R u127 Z3292 127)⟩,⟨⟨(R u79 Z658 79),Z6136,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1834 36),(R Z7085 u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2790,Z3697⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),Z6452,(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨Z2142,Z7486,Z2142,Z2142⟩,(R u26 Z2984 26),(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R (R Z5722 u32 32) u38 38) u96 96) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1201,Z6729,Z1201,Z1201⟩,⟨Z2386,Z7698,Z2386,Z2386⟩,Z3212⟩,⟨⟨(R u65 Z437 65),Z5995,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1497,Z6889,Z1497,Z1497⟩,(R u113 Z2622 113),Z3394⟩,⟨⟨Z709,Z6260,Z709,Z709⟩,⟨Z2015,Z7127,Z2015,Z2015⟩,(R u127 Z2841 127),Z3759⟩,⟨⟨(R Z966 u81 81),Z6504,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2168,(R Z7510 u88 88),Z2168,Z2168⟩,(R u63 Z3025 63),(R (R Z5116 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5211 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1012 82),Z6562,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u108 Z2224 108),(R Z7536 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3099⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5798 u38 38) u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u26 (R Z1314 u18 18) 26),(R Z6795 u88 88),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2478,Z7756,Z2478,Z2478⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z510 u90 90),Z6056,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6956 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2684,Z3536⟩,⟨⟨(R u15 Z739 15),(R Z6354 u88 88),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2064,(R Z7317 u88 88),Z2064,Z2064⟩,Z2899,Z3831⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5458 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1085 22),Z6620,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2313,(R Z7566 u88 88),Z2313,Z2313⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z346 79),Z5843,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1393,Z6830,Z1393,Z1393⟩,⟨(R u113 Z2531 113),Z7852,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R u12 Z589 12) u44 44),Z6100,(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6992,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u113 Z2733 113),Z3639⟩,⟨⟨Z758,(R Z6400 u88 88),Z758,Z758⟩,⟨(R Z2109 u33 33),Z7434,(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R u113 Z2947 113),Z3880⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z5627,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R Z1176 u88 88),Z6704,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2355,Z7670,Z2355,Z2355⟩,Z3189⟩,⟨⟨Z397,Z5972,Z397,Z397⟩,⟨Z1471,Z6855,Z1471,Z1471⟩,(R u113 (R u82 Z2574 82) 113),(R u127 Z3298 127)⟩,⟨⟨Z688,Z6156,Z688,Z688⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z7089 u88 88),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R (R Z2803 u86 86) u102 102),Z3710⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),Z6464,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z2146,(R Z7491 u88 88),Z2146,Z2146⟩,Z2997,(R (R Z4852 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5729 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1274,Z6742,Z1274,Z1274⟩,⟨(R Z2395 u102 102),Z7716,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3216⟩,⟨⟨(R u65 Z447 65),Z6014,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1506 26),Z6921,(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u113 Z2633 113),Z3433⟩,⟨⟨Z714,Z6284,Z714,Z714⟩,⟨Z2024,Z7133,Z2024,Z2024⟩,(R u127 Z2850 127),Z3763⟩,⟨⟨Z975,Z6524,Z975,Z975⟩,⟨(R u108 Z2175 108),(R Z7514 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u127 Z3050 127),(R (R Z5142 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5157 u38 38) u102 102),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z988,Z6536,Z988,Z988⟩,⟨Z2180,(R Z7520 u88 88),Z2180,Z2180⟩,(R u127 Z3062 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z5740 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1289 26),Z6767,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7734,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3221⟩,⟨⟨Z459,Z6023,Z459,Z459⟩,⟨(R u26 Z1519 26),Z6937,(R u26 Z1519 26),(R u26 Z1519 26)⟩,Z2647,Z3452⟩,⟨⟨Z719,Z6306,Z719,Z719⟩,⟨Z2030,Z7159,Z2030,Z2030⟩,Z2872,Z3771⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5265 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1063,Z6572,Z1063,Z1063⟩,⟨(R u108 Z2269 108),(R Z7548 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3108⟩,⟨⟨(R u15 Z308 15),(R (R Z5803 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1369,(R Z6803 u88 88),Z1369,Z1369⟩,⟨(R u108 Z2497 108),Z7767,(R u108 Z2497 108),(R u108 Z2497 108)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z525 15),Z6064,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6973,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,(R Z2696 u100 100),Z3566⟩,⟨⟨(R u79 Z745 79),(R Z6364 u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z7400 u88 88),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R Z2909 u88 88),Z3858⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5484,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1096 22),Z6644,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2338,Z7641,Z2338,Z2338⟩,(R u127 Z3153 127)⟩,⟨⟨Z372,Z5872,Z372,Z372⟩,⟨(R u12 Z1404 12),Z6838,(R u12 Z1404 12),(R u12 Z1404 12)⟩,(R u49 Z2543 49),(R u63 Z3265 63)⟩,⟨⟨(R u15 Z634 15),(R Z6116 u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1821 36),Z7019,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u113 Z2745 113),Z3668⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z6412,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z2130 u97 97),Z7443,(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u113 Z2958 113),Z4771⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5656 u32 32) u96 96),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 Z1183 22),Z6716,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R Z2374 u38 38),Z7687,(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3199⟩,⟨⟨(R Z404 u88 88),Z5982,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1482,Z6873,Z1482,Z1482⟩,(R u49 Z2595 49),Z3324⟩,⟨⟨Z702,Z6168,Z702,Z702⟩,⟨(R (R Z1920 u97 97) u102 102),Z7107,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R u63 Z2811 63),Z3721⟩,⟨⟨Z949,Z6484,Z949,Z949⟩,⟨(R Z2157 u44 44),(R Z7502 u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3012,(R (R Z4858 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5163 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z999 82),Z6547,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2189,(R Z7525 u88 88),Z2189,Z2189⟩,Z3086⟩,⟨⟨Z247,(R (R Z5750 u32 32) u96 96),Z247,Z247⟩,⟨(R u26 Z1295 26),Z6782,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7739,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3225⟩,⟨⟨(R u26 Z478 26),Z6030,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6947 u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,Z2665,Z3467⟩,⟨⟨Z723,Z6316,Z723,Z723⟩,⟨Z2038,Z7169,Z2038,Z2038⟩,Z2883,Z3813⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5282 u38 38) u102 102),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6591,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z7553 u88 88),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3112⟩,⟨⟨(R u79 Z331 79),(R (R Z5810 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1377,Z6819,Z1377,Z1377⟩,⟨(R u49 Z2511 49),Z7830,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z555 79),Z6088,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,Z6980,Z1765,Z1765⟩,Z2700,Z3589⟩,⟨⟨(R u79 Z749 79),(R Z6380 u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z7408 u88 88),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u49 Z2920 49),Z3864⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5600 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1153,Z6671,Z1153,Z1153⟩,⟨Z2344,Z7646,Z2344,Z2344⟩,(R u127 Z3164 127)⟩,⟨⟨Z379,Z5942,Z379,Z379⟩,⟨Z1429,Z6844,Z1429,Z1429⟩,(R u49 Z2549 49),(R u63 Z3270 63)⟩,⟨⟨(R u79 Z648 79),Z6128,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u36 Z1828 36),Z7070,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u22 Z2768 22),Z3686⟩,⟨⟨(R u79 Z793 79),Z6440,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2135 u97 97),Z7458,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z2977,Z4781⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R (R Z5719 u32 32) u38 38) u96 96) u102 102),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1194 22),Z6721,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2380,Z7694,Z2380,Z2380⟩,Z3209⟩,⟨⟨(R u1 Z424 1),Z5991,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1494,Z6882,Z1494,Z1494⟩,(R u49 Z2609 49),Z3328⟩,⟨⟨Z706,Z6248,Z706,Z706⟩,⟨Z2004,Z7116,Z2004,Z2004⟩,(R u127 Z2834 127),Z3747⟩,⟨⟨Z953,Z6494,Z953,Z953⟩,⟨(R u108 Z2164 108),(R Z7506 u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R Z3016 u90 90),(R (R Z4872 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5175,Z35,Z35⟩,⟨Z1006,Z6558,Z1006,Z1006⟩,⟨(R u108 Z2218 108),(R Z7530 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R Z3095 u44 44)⟩,⟨⟨Z284,(R (R Z5792 u38 38) u102 102),Z284,Z284⟩,⟨(R u26 Z1304 26),Z6791,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2454,Z7752,Z2454,Z2454⟩,Z3229⟩,⟨⟨(R Z507 u76 76),(R Z6047 u88 88),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6952 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2678,Z3506⟩,⟨⟨(R u15 Z731 15),Z6346,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z2048 36),(R Z7308 u88 88),(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z2891,Z3828⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5453,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u22 Z1079 22),Z6600,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z7563 u88 88),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u79 Z341 79),(R (R Z5814 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1389,Z6826,Z1389,Z1389⟩,⟨(R u113 Z2526 113),Z7841,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u12 Z579 12),Z6096,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1809,Z6985,Z1809,Z1809⟩,(R u113 Z2727 113),Z3632⟩,⟨⟨(R u79 Z754 79),(R Z6392 u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2105 u33 33),Z7424,(R Z2105 u33 33),(R Z2105 u33 33)⟩,(R u113 Z2940 113),Z3874⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z5604 u32 32) u96 96),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1168,Z6696,Z1168,Z1168⟩,⟨Z2349,Z7653,Z2349,Z2349⟩,Z3177⟩,⟨⟨Z390,Z5956,Z390,Z390⟩,⟨(R (R Z1445 u76 76) u96 96),Z6849,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,(R u113 (R u82 Z2571 82) 113),(R u127 Z3293 127)⟩,⟨⟨(R u79 Z659 79),Z6140,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1837 36),(R Z7086 u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R Z2800 u102 102),Z3699⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),Z6456,(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨Z2143,Z7488,Z2143,Z2143⟩,Z2986,Z4836⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R (R Z5723 u32 32) u38 38) u96 96) u102 102),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1207 u32 32),(R Z6734 u88 88),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2387,Z7702,Z2387,Z2387⟩,Z3213⟩,⟨⟨(R u65 Z440 65),Z5996,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1499,Z6898,Z1499,Z1499⟩,(R u113 Z2623 113),Z3395⟩,⟨⟨Z711,Z6264,Z711,Z711⟩,⟨Z2016,Z7128,Z2016,Z2016⟩,(R u127 Z2846 127),Z3760⟩,⟨⟨(R Z967 u81 81),Z6512,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2169,(R Z7511 u88 88),Z2169,Z2169⟩,(R u63 Z3037 63),(R (R (R (R Z5139 u32 32) u38 38) u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5236 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1016,Z6563,Z1016,Z1016⟩,⟨(R u108 Z2225 108),(R Z7537 u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u108 Z3100 108)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5799 u38 38) u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1341,(R Z6796 u88 88),Z1341,Z1341⟩,⟨(R Z2479 u44 44),Z7758,(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z6058,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6957 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2686,Z3538⟩,⟨⟨(R u15 Z741 15),(R Z6356 u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2065,Z7340,Z2065,Z2065⟩,Z2902,Z3832⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5460 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1086 22),Z6624,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2318,Z7586,Z2318,Z2318⟩,(R u63 Z3128 63)⟩,⟨⟨Z354,Z5863,Z354,Z354⟩,⟨Z1394,Z6832,Z1394,Z1394⟩,(R u113 Z2534 113),(R u127 Z3260 127)⟩,⟨⟨(R (R u12 Z590 12) u44 44),Z6106,(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6998,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u113 Z2738 113),Z3641⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z6402,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z2110,Z7435,Z2110,Z2110⟩,(R u113 Z2952 113),Z3881⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5643,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1177 u88 88),Z6707,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2360,Z7671,Z2360,Z2360⟩,Z3194⟩,⟨⟨(R Z400 u88 88),(R Z5974 u88 88),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1478,Z6866,Z1478,Z1478⟩,(R u113 Z2575 113),Z3317⟩,⟨⟨Z689,Z6159,Z689,Z689⟩,⟨(R Z1897 u33 33),(R Z7091 u88 88),(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R (R Z2804 u86 86) u102 102),Z3713⟩,⟨⟨Z917,Z6472,Z917,Z917⟩,⟨Z2153,(R Z7494 u88 88),Z2153,Z2153⟩,Z3002,(R (R Z4853 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5730 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6744,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2396 u102 102),Z7727,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3217⟩,⟨⟨(R u65 Z449 65),Z6016,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u22 Z1508 22),(R Z6932 u88 88),(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u113 Z2634 113),Z3434⟩,⟨⟨Z715,Z6286,Z715,Z715⟩,⟨Z2025,Z7134,Z2025,Z2025⟩,(R u127 Z2852 127),Z3764⟩,⟨⟨Z976,Z6528,Z976,Z976⟩,⟨(R u108 Z2176 108),(R Z7515 u88 88),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u127 Z3051 127),(R (R Z5144 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5158 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,Z6539,Z989,Z989⟩,⟨Z2181,(R Z7521 u88 88),Z2181,Z2181⟩,(R u127 Z3063 127)⟩,⟨⟨(R u65 Z238 65),(R (R Z5741 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1291 26),Z6768,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7735,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3222⟩,⟨⟨(R u26 (R u12 Z471 12) 26),Z6024,(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨Z1536,Z6943,Z1536,Z1536⟩,(R u36 Z2655 36),Z3458⟩,⟨⟨Z720,Z6310,Z720,Z720⟩,⟨(R u36 Z2035 36),Z7160,(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z2875,Z3773⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z5266 u32 32) u96 96),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1064,Z6580,Z1064,Z1064⟩,⟨(R u108 Z2271 108),(R Z7549 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u108 Z3109 108)⟩,⟨⟨(R u15 Z309 15),(R (R Z5807 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1370,(R Z6804 u88 88),Z1370,Z1370⟩,⟨(R u108 Z2498 108),Z7779,(R u108 Z2498 108),(R u108 Z2498 108)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z531 15),Z6067,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6975,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,(R Z2697 u100 100),Z3572⟩,⟨⟨(R u79 Z746 79),(R Z6367 u88 88),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z7401 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R Z2910 u88 88),Z3860⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5486,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 (R Z1101 u18 18) 22),Z6663,(R u22 (R Z1101 u18 18) 22),(R u22 (R Z1101 u18 18) 22)⟩,⟨Z2340,Z7642,Z2340,Z2340⟩,(R u127 Z3154 127)⟩,⟨⟨Z375,Z5907,Z375,Z375⟩,⟨(R u26 (R u12 Z1408 12) 26),Z6839,(R u26 (R u12 Z1408 12) 26),(R u26 (R u12 Z1408 12) 26)⟩,(R u49 Z2544 49),(R u63 Z3266 63)⟩,⟨⟨(R u79 Z645 79),Z6120,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1822 36),Z7034,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2750,Z3680⟩,⟨⟨(R u15 Z767 15),Z6416,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2131 u97 97),Z7444,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z2961,(R (R Z4773 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5673 u38 38) u102 102),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1185 22),(R Z6717 u88 88),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2375,Z7688,Z2375,Z2375⟩,Z3200⟩,⟨⟨(R Z405 u88 88),Z5986,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1490,Z6878,Z1490,Z1490⟩,(R u49 Z2596 49),Z3325⟩,⟨⟨Z703,(R Z6238 u88 88),Z703,Z703⟩,⟨(R (R Z1922 u97 97) u102 102),Z7108,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R u63 Z2814 63),Z3733⟩,⟨⟨Z950,Z6488,Z950,Z950⟩,⟨(R Z2159 u44 44),(R Z7503 u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R Z3013 u90 90),(R (R Z4868 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5164 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1000 82),Z6548,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z2212 u44 44),(R Z7527 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3092 u44 44)⟩,⟨⟨(R u22 Z261 22),(R (R Z5751 u32 32) u96 96),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u26 Z1298 26),Z6783,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7740,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3226⟩,⟨⟨Z492,Z6032,Z492,Z492⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6948 u88 88),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R u36 Z2666 36),Z3498⟩,⟨⟨(R u15 Z727 15),Z6320,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2039,Z7170,Z2039,Z2039⟩,Z2884,Z3814⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5283 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z6592,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z7556 u88 88),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,(R u108 Z3113 108)⟩,⟨⟨(R u79 Z334 79),(R (R Z5811 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1381,Z6820,Z1381,Z1381⟩,⟨(R u49 Z2518 49),Z7837,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z556 79),Z6090,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u36 Z1770 36),Z6981,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u49 Z2706 49),Z3591⟩,⟨⟨(R u79 Z750 79),(R Z6386 u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2083,(R Z7409 u88 88),Z2083,Z2083⟩,(R u49 Z2921 49),Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5601 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1154,Z6690,Z1154,Z1154⟩,⟨Z2345,Z7649,Z2345,Z2345⟩,(R u127 Z3165 127)⟩,⟨⟨Z380,Z5943,Z380,Z380⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6845,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R u113 Z2568 113),(R u63 Z3272 63)⟩,⟨⟨(R u79 Z656 79),Z6131,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1830 36),(R Z7083 u88 88),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R Z2774 u38 38),Z3688⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z6448,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2136,Z7471,Z2136,Z2136⟩,(R u26 Z2978 26),Z4782⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R (R Z5720 u32 32) u38 38) u96 96) u102 102),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1195 22),Z6722,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2381,Z7695,Z2381,Z2381⟩,Z3210⟩,⟨⟨(R u1 Z426 1),Z5992,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1495,Z6886,Z1495,Z1495⟩,(R u49 Z2610 49),Z3380⟩,⟨⟨Z707,Z6250,Z707,Z707⟩,⟨Z2009,Z7117,Z2009,Z2009⟩,(R u127 Z2837 127),Z3756⟩,⟨⟨(R Z964 u81 81),Z6496,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u108 Z2165 108),(R Z7508 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R Z3017 u90 90),(R (R Z4873 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5178,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1010 82),Z6559,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u108 Z2219 108),(R Z7532 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R Z3096 u44 44)⟩,⟨⟨(R Z294 u86 86),(R (R Z5793 u38 38) u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u26 Z1307 26),(R Z6793 u88 88),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2476 u44 44),Z7753,(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u63 Z3233 63)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z6048 u88 88),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6953 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2680,Z3510⟩,⟨⟨(R u15 Z735 15),Z6348,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z2049 36),(R Z7309 u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z2896,Z3829⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5455 u32 32) u38 38) u96 96) u102 102),Z88,Z88⟩,⟨(R u22 Z1080 22),Z6608,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z7564 u88 88),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3119⟩,⟨⟨(R u79 Z343 79),(R (R Z5815 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1390,Z6827,Z1390,Z1390⟩,⟨(R u113 Z2527 113),Z7849,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R u12 Z587 12) u44 44),Z6098,(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,⟨Z1810,Z6989,Z1810,Z1810⟩,(R u113 Z2731 113),Z3633⟩,⟨⟨(R u79 Z755 79),(R Z6395 u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2107 u33 33),Z7431,(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u113 Z2943 113),Z3875⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),(R (R Z5605 u32 32) u96 96),(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,⟨Z1171,Z6700,Z1171,Z1171⟩,⟨Z2351,Z7657,Z2351,Z2351⟩,Z3183⟩,⟨⟨Z392,Z5960,Z392,Z392⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6853,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R u113 Z2572 113),(R u127 Z3295 127)⟩,⟨⟨(R u79 Z660 79),Z6144,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z7087 u88 88),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,(R Z2801 u86 86),Z3701⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u86 86),Z6459,(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨Z2144,(R Z7489 u88 88),Z2144,Z2144⟩,Z2992,(R (R (R (R Z4850 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R (R Z5724 u32 32) u38 38) u96 96) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1235,Z6738,Z1235,Z1235⟩,⟨Z2390,Z7703,Z2390,Z2390⟩,Z3214⟩,⟨⟨(R u65 Z441 65),Z6004,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1500,Z6899,Z1500,Z1500⟩,(R u113 Z2624 113),Z3399⟩,⟨⟨Z712,Z6268,Z712,Z712⟩,⟨Z2019,Z7130,Z2019,Z2019⟩,(R u127 Z2847 127),Z3761⟩,⟨⟨(R Z969 u81 81),Z6520,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u108 Z2173 108),(R Z7512 u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u127 Z3045 127),(R (R Z5140 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5238 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1021 u88 88),Z6564,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2229,(R Z7538 u88 88),Z2229,Z2229⟩,Z3101⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5800 u38 38) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1356,(R Z6797 u88 88),Z1356,Z1356⟩,⟨(R u108 Z2491 108),Z7763,(R u108 Z2491 108),(R u108 Z2491 108)⟩,(R u63 Z3242 63)⟩,⟨⟨Z512,Z6060,Z512,Z512⟩,⟨Z1712,(R Z6958 u88 88),Z1712,Z1712⟩,Z2688,Z3551⟩,⟨⟨(R u79 Z742 79),(R Z6358 u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2066,Z7343,Z2066,Z2066⟩,Z2906,Z3847⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5461 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1090 22),Z6628,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2319,Z7633,Z2319,Z2319⟩,(R u63 Z3140 63)⟩,⟨⟨Z365,Z5864,Z365,Z365⟩,⟨(R u26 (R u12 Z1397 12) 26),Z6835,(R u26 (R u12 Z1397 12) 26),(R u26 (R u12 Z1397 12) 26)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u127 Z3261 127)⟩,⟨⟨(R (R u12 Z591 12) u44 44),Z6108,(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6999,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u113 Z2739 113),Z3661⟩,⟨⟨(R u15 Z760 15),Z6404,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2112,Z7437,Z2112,Z2112⟩,(R u113 Z2953 113),Z3883⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z5644,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R Z1179 u88 88),Z6708,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2361,Z7677,Z2361,Z2361⟩,Z3195⟩,⟨⟨Z401,(R Z5976 u88 88),Z401,Z401⟩,⟨Z1479,Z6867,Z1479,Z1479⟩,(R u113 (R u82 Z2576 82) 113),Z3319⟩,⟨⟨Z690,Z6160,Z690,Z690⟩,⟨Z1911,(R Z7092 u88 88),Z1911,Z1911⟩,(R (R Z2805 u86 86) u102 102),Z3716⟩,⟨⟨(R Z940 u17 17),Z6478,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2154,(R Z7498 u88 88),Z2154,Z2154⟩,Z3003,(R (R Z4855 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5735 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6745,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2398 u102 102),Z7730,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3218⟩,⟨⟨(R u65 Z450 65),Z6018,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u22 Z1509 22),Z6934,(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R u113 Z2635 113),Z3437⟩,⟨⟨Z716,Z6290,Z716,Z716⟩,⟨Z2027,Z7135,Z2027,Z2027⟩,Z2855,Z3765⟩,⟨⟨Z977,Z6532,Z977,Z977⟩,⟨(R u108 Z2177 108),(R Z7516 u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u127 Z3056 127),(R (R Z5145 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5159 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z995,Z6540,Z995,Z995⟩,⟨Z2182,(R Z7522 u88 88),Z2182,Z2182⟩,Z3068⟩,⟨⟨(R u65 Z239 65),(R (R Z5744 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1292 26),(R Z6779 u88 88),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7737,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3223⟩,⟨⟨(R u12 Z472 12),Z6027,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z6944,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,(R u36 Z2661 36),Z3460⟩,⟨⟨Z721,Z6311,Z721,Z721⟩,⟨(R u36 Z2036 36),Z7162,(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z2878,Z3774⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5267 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6588,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u108 Z2274 108),(R Z7550 u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3110⟩,⟨⟨(R u15 Z320 15),(R (R Z5808 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1371,(R Z6805 u88 88),Z1371,Z1371⟩,⟨Z2504,Z7794,Z2504,Z2504⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z550 79),Z6068,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6978,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,(R Z2698 u100 100),Z3575⟩,⟨⟨(R u79 Z747 79),(R Z6372 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2080 u102 102),(R Z7404 u88 88),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R Z2911 u88 88),Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5502,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,Z6664,Z1129,Z1129⟩,⟨Z2342,Z7643,Z2342,Z2342⟩,(R u127 Z3162 127)⟩,⟨⟨Z376,Z5914,Z376,Z376⟩,⟨(R u26 (R u12 Z1410 12) 26),Z6841,(R u26 (R u12 Z1410 12) 26),(R u26 (R u12 Z1410 12) 26)⟩,(R u49 Z2546 49),(R u63 Z3267 63)⟩,⟨⟨(R u79 Z646 79),Z6122,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1824 36),(R Z7054 u88 88),(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2753,Z3683⟩,⟨⟨(R u79 Z786 79),Z6438,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2133 u97 97),Z7450,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2965,(R (R Z4775 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R (R Z5717 u32 32) u38 38) u96 96) u102 102),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u22 Z1186 22),Z6719,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2377,Z7690,Z2377,Z2377⟩,Z3201⟩,⟨⟨Z406,Z5988,Z406,Z406⟩,⟨Z1491,Z6880,Z1491,Z1491⟩,(R u49 Z2597 49),Z3326⟩,⟨⟨Z704,Z6242,Z704,Z704⟩,⟨(R Z1923 u97 97),Z7112,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u63 Z2815 63),Z3742⟩,⟨⟨Z951,Z6490,Z951,Z951⟩,⟨(R Z2162 u44 44),(R Z7504 u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R Z3014 u90 90),(R (R Z4869 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5167,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1004,Z6555,Z1004,Z1004⟩,⟨(R Z2214 u44 44),(R Z7528 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3093⟩,⟨⟨(R Z269 u38 38),(R (R Z5752 u32 32) u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1300 26),Z6784,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7748,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3227⟩,⟨⟨Z503,Z6038,Z503,Z503⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z6949 u88 88),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,(R u36 Z2667 36),Z3500⟩,⟨⟨(R u15 Z728 15),Z6339,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2040,Z7171,Z2040,Z2040⟩,Z2886,Z3823⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z5432 u32 32) u96 96),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1075 u81 81),Z6596,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z7561 u88 88),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u79 Z335 79),(R (R Z5812 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1382,Z6822,Z1382,Z1382⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z7839,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z557 79),Z6091,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u36 Z1772 36),Z6982,(R u36 Z1772 36),(R u36 Z1772 36)⟩,(R u49 Z2707 49),Z3613⟩,⟨⟨(R u79 Z751 79),(R Z6388 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2084,(R Z7410 u88 88),Z2084,Z2084⟩,(R u49 Z2927 49),Z3868⟩⟩,⟨⟨⟨Z139,(R (R Z5602 u32 32) u96 96),Z139,Z139⟩,⟨Z1155,Z6691,Z1155,Z1155⟩,⟨Z2347,Z7650,Z2347,Z2347⟩,(R u127 Z3166 127)⟩,⟨⟨Z383,Z5946,Z383,Z383⟩,⟨(R (R Z1442 u90 90) u96 96),Z6846,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,(R u113 Z2569 113),(R u127 Z3291 127)⟩,⟨⟨(R u79 Z657 79),Z6132,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1831 36),(R Z7084 u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2781,Z3690⟩,⟨⟨(R u82 Z906 82),Z6450,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2141,Z7472,Z2141,Z2141⟩,(R u26 Z2981 26),(R (R Z4802 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R (R Z5721 u32 32) u38 38) u96 96) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1198 22),Z6728,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2384,Z7696,Z2384,Z2384⟩,Z3211⟩,⟨⟨(R u65 Z434 65),Z5994,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1496,(R Z6887 u88 88),Z1496,Z1496⟩,(R u113 Z2621 113),Z3392⟩,⟨⟨Z708,Z6256,Z708,Z708⟩,⟨Z2010,Z7126,Z2010,Z2010⟩,(R u127 Z2840 127),Z3758⟩,⟨⟨(R Z965 u81 81),Z6500,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u108 Z2166 108),(R Z7509 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u63 Z3024 63),(R (R Z5091 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5184,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1011 82),Z6560,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u108 Z2223 108),(R Z7535 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R Z3097 u44 44)⟩,⟨⟨(R Z295 u102 102),(R (R Z5797 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 (R Z1310 u18 18) 26),(R Z6794 u88 88),(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R Z2477 u44 44),Z7755,(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 Z3235 63)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z6054,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6955 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2682,Z3528⟩,⟨⟨(R u15 Z737 15),(R Z6350 u88 88),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2054 u38 38),(R Z7310 u88 88),(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z2897,Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5456 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1084 22),Z6619,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2300,(R Z7565 u88 88),Z2300,Z2300⟩,Z3124⟩,⟨⟨(R u79 Z344 79),(R (R Z5816 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1392,Z6829,Z1392,Z1392⟩,⟨(R u113 Z2530 113),Z7850,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3258 127)⟩,⟨⟨(R (R u12 Z588 12) u44 44),Z6099,(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6990,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u113 Z2732 113),Z3637⟩,⟨⟨(R u79 Z757 79),(R Z6398 u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2108 u33 33),Z7432,(R Z2108 u33 33),(R Z2108 u33 33)⟩,(R u113 Z2946 113),Z3876⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z5606 u32 32) u96 96),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1174,Z6703,Z1174,Z1174⟩,⟨Z2352,Z7658,Z2352,Z2352⟩,Z3188⟩,⟨⟨Z394,Z5968,Z394,Z394⟩,⟨Z1452,Z6854,Z1452,Z1452⟩,(R u113 Z2573 113),(R u127 Z3296 127)⟩,⟨⟨Z671,Z6148,Z671,Z671⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z7088 u88 88),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,(R (R Z2802 u86 86) u102 102),Z3703⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z6460,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2145,(R Z7490 u88 88),Z2145,Z2145⟩,Z2994,(R (R Z4851 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5728 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1273,Z6739,Z1273,Z1273⟩,⟨Z2393,Z7715,Z2393,Z2393⟩,Z3215⟩,⟨⟨(R u65 Z446 65),Z6008,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 (R u22 Z1505 22) 26),(R Z6918 u88 88),(R u26 (R u22 Z1505 22) 26),(R u26 (R u22 Z1505 22) 26)⟩,(R u113 Z2632 113),Z3432⟩,⟨⟨Z713,Z6280,Z713,Z713⟩,⟨Z2022,Z7131,Z2022,Z2022⟩,(R u127 Z2849 127),Z3762⟩,⟨⟨Z970,Z6522,Z970,Z970⟩,⟨(R u108 Z2174 108),(R Z7513 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u127 Z3049 127),(R (R Z5141 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5259 u32 32) u38 38) u96 96) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z6567,Z1023,Z1023⟩,⟨Z2235,(R Z7539 u88 88),Z2235,Z2235⟩,(R u108 Z3105 108)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5801 u38 38) u102 102),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1364,(R Z6799 u88 88),Z1364,Z1364⟩,⟨(R u108 Z2492 108),Z7765,(R u108 Z2492 108),(R u108 Z2492 108)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z6062,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6971,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,Z2691,Z3563⟩,⟨⟨(R u79 Z743 79),(R Z6360 u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2076,Z7346,Z2076,Z2076⟩,(R Z2907 u88 88),Z3848⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5462 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1091 22),Z6638,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2327,Z7634,Z2327,Z2327⟩,(R u127 Z3151 127)⟩,⟨⟨Z366,Z5866,Z366,Z366⟩,⟨(R u26 Z1398 26),Z6836,(R u26 Z1398 26),(R u26 Z1398 26)⟩,Z2541,(R u127 Z3263 127)⟩,⟨⟨Z618,Z6112,Z618,Z618⟩,⟨(R Z1817 u97 97),Z7006,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u113 Z2743 113),Z3665⟩,⟨⟨(R u15 Z762 15),Z6408,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2113,Z7441,Z2113,Z2113⟩,(R u113 Z2955 113),Z3885⟩⟩,⟨⟨⟨Z173,Z5650,Z173,Z173⟩,⟨(R Z1180 u88 88),Z6710,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2364,Z7683,Z2364,Z2364⟩,Z3196⟩,⟨⟨(R Z402 u88 88),Z5978,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1480,Z6870,Z1480,Z1480⟩,(R u113 (R u82 Z2577 82) 113),Z3320⟩,⟨⟨Z691,Z6164,Z691,Z691⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z7093 u88 88),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,Z2806,Z3718⟩,⟨⟨(R Z941 u17 17),Z6480,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2155,(R Z7500 u88 88),Z2155,Z2155⟩,Z3005,(R (R Z4856 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5736 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6747,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2400 u102 102),Z7731,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3219⟩,⟨⟨(R u65 Z452 65),Z6019,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 (R u22 Z1517 22) 26),Z6935,(R u26 (R u22 Z1517 22) 26),(R u26 (R u22 Z1517 22) 26)⟩,(R u113 Z2636 113),Z3439⟩,⟨⟨Z717,Z6292,Z717,Z717⟩,⟨Z2028,Z7136,Z2028,Z2028⟩,Z2859,Z3767⟩,⟨⟨Z978,Z6534,Z978,Z978⟩,⟨(R u108 Z2178 108),(R Z7518 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u127 Z3057 127),(R (R Z5146 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24932 ok24932)
