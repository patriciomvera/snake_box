import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s26575 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 127550328815676) (lf 90117)) (node (lf 105563922071696) (lf 7084387479601361141788) (lf 105563922071696) (lf 105563922071696)) (node (lf 129206509461643) (lf 860285396368900132) (lf 129206509461643) (lf 129206509461643)) (node (lf 2023543) (lf 765688910251900940) (lf 2023543) (lf 2023543))) (node (node (lf 9731907719) (lf 107212853395484) (lf 9731907719) (lf 9731907719)) (node (lf 8781505959233624260750) (lf 131955086458956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698504347) (lf 105015306502194) (lf 14698504347) (lf 14698504347)) (node (lf 2056439) (lf 114361155076116) (lf 2056439) (lf 2056439))) (node (node (lf 18143082815497) (lf 102265520914490) (lf 18143082815497) (lf 18143082815497)) (node (lf 101717107957927) (lf 8855355995265201438784) (lf 101717107957927) (lf 101717107957927)) (node (lf 129757943210148) (lf 7785406532) (lf 129757943210148) (lf 129757943210148)) (node (lf 3490077) (lf 8707755005684329529380) (lf 3490077) (lf 3490077))) (node (node (lf 3959644171) (lf 12214255640) (lf 3959644171) (lf 3959644171)) (node (lf 1564859) (lf 1062954524547579912) (lf 1564859) (lf 1564859)) (node (lf 16175177933) (lf 936838891573641224) (lf 16175177933) (lf 16175177933)) (node (lf 3260743) (lf 8707691962986127622194) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597575) (lf 13086933027) (lf 127550328815684) (lf 1597575)) (node (lf 15369412773) (lf 9298239962830412316700) (lf 15369412773) (lf 15369412773)) (node (lf 15906480331) (lf 1044957720103157796) (lf 15906480331) (lf 15906480331)) (node (lf 13872528070710259417144) (lf 8707691942095406694412) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13624254603) (lf 12886237248) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 16912449656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 778331) (lf 105015709155384) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 7785119764) (lf 8658034753) (lf 8658034753))) (node (node (lf 1543675923) (lf 113262784675918) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813337) (lf 981896875395989580) (lf 31339772813337) (lf 31339772813337)) (node (lf 16577781927) (lf 122609103437898) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 8707691956389057855526) (lf 3227943) (lf 3227943))) (node (node (lf 33537051025421) (lf 918833285130780696) (lf 33537051025421) (lf 33537051025421)) (node (lf 1630403) (lf 105012756250636) (lf 1630403) (lf 1630403)) (node (lf 16175194347) (lf 801715508247674888) (lf 16175194347) (lf 16175194347)) (node (lf 3539287) (lf 891810588257730610) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4630814725) (lf 1080971122617221136) (lf 1062977069367787624) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 105565196386356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125297862) (lf 105014501195814) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250203) (lf 891789699818504204) (lf 16846250203) (lf 16846250203))) (node (node (lf 9887797105876965343236) (lf 16107044899) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339638579221) (lf 7527109350565335220276) (lf 31339638579221) (lf 31339638579221)) (node (lf 843811) (lf 13959422012) (lf 843811) (lf 843811)) (node (lf 3326211) (lf 129749620506644) (lf 3326211) (lf 3326211))) (node (node (lf 29138736029701) (lf 918813493921251344) (lf 29138736029701) (lf 29138736029701)) (node (lf 1531963) (lf 12818571332) (lf 1531963) (lf 1531963)) (node (lf 7315742763) (lf 12818743378) (lf 7315742763) (lf 7315742763)) (node (lf 3309875) (lf 936846590436851754) (lf 3309875) (lf 3309875))) (node (node (lf 221199) (lf 112155958018072) (lf 221199) (lf 221199)) (node (lf 13893165191) (lf 122606686879764) (lf 13893165191) (lf 13893165191)) (node (lf 1657395039200723048) (lf 1062924286098440200) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3309923) (lf 1044936275599589432) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208302727) (lf 119859854393368) (lf 11208302727) (lf 11208302727)) (node (lf 1941669) (lf 119859250413626) (lf 1941669) (lf 1941669)) (node (lf 12470404365078690807826) (lf 122606955675690) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17249050861) (lf 114360215437332) (lf 17249050861) (lf 17249050861))) (node (node (lf 5301739535) (lf 107214061355054) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299797) (lf 864791189785149494) (lf 64325524299797) (lf 64325524299797)) (node (lf 1990851) (lf 111055641018431) (lf 1990851) (lf 1990851)) (node (lf 3440913) (lf 8707691955289546227748) (lf 3440913) (lf 3440913))) (node (node (lf 12282159251) (lf 9664659472) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 1004403881100640264) (lf 68723839311931) (lf 68723839311931)) (node (lf 1941613) (lf 630578718649188360) (lf 1941613) (lf 1941613)) (node (lf 3350935) (lf 114360618352682) (lf 3350935) (lf 3350935))) (node (node (lf 1564815) (lf 102265050841116) (lf 1564815) (lf 1564815)) (node (lf 50032947060747) (lf 13960208404) (lf 50032947060747) (lf 50032947060747)) (node (lf 7852679219) (lf 114358604693516) (lf 7852679219) (lf 7852679219)) (node (lf 3539313) (lf 13959200828) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 129750157590588) (lf 155659)) (node (lf 417827) (lf 837755300651417628) (lf 417827) (lf 417827)) (node (lf 8634058123378647646346) (lf 105014366863396) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147447) (lf 936846588423585804) (lf 8121147447) (lf 8121147447))) (node (node (lf 1006739467) (lf 1134996726765027356) (lf 1006739467) (lf 1006739467)) (node (lf 12953444497) (lf 13825409102) (lf 12953444497) (lf 12953444497)) (node (lf 2072795) (lf 1062947375842844722) (lf 2072795) (lf 2072795)) (node (lf 2023663) (lf 101159096746004) (lf 2023663) (lf 2023663))) (node (node (lf 1224996691971784712) (lf 105564055715904) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135802102669479) (lf 9298086860234290741312) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047274567) (lf 108858027163718) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 114360215814180) (lf 3440927) (lf 3440927))) (node (node (lf 10537361547) (lf 13825064984) (lf 10537361547) (lf 10537361547)) (node (lf 11806208975238779568160) (lf 74774576095240) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9298240007368016167116) (lf 6789167505832317108232) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3391821) (lf 114361155158066) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597587) (lf 734172510832263184) (lf 127551134302276) (lf 1597587)) (node (lf 56628540203047) (lf 102266258800686) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306155323533) (lf 122606553301028) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389615707) (lf 114358605021196) (lf 8389615707) (lf 8389615707))) (node (node (lf 13624369291) (lf 13691543628) (lf 13624369291) (lf 13624369291)) (node (lf 133602945179827) (lf 9297969756748374245422) (lf 133602945179827) (lf 133602945179827)) (node (lf 1827023) (lf 1062954527768805432) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 5503483924) (lf 17249050865) (lf 17249050865))) (node (node (lf 3422740499) (lf 13087211606) (lf 3422740499) (lf 3422740499)) (node (lf 66524279136281) (lf 113256140816462) (lf 66524279136281) (lf 66524279136281)) (node (lf 66528037642343) (lf 127558315802728) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162411) (lf 1044926379994873894) (lf 3162411) (lf 3162411))) (node (node (lf 33537050976269) (lf 918834384642424856) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940561512599404548) (lf 105012756365324) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943791) (lf 828737106011947016) (lf 16040943791) (lf 16040943791)) (node (lf 3318163) (lf 1044932977064820786) (lf 3318163) (lf 3318163)))) (node (node (node (lf 90169349832837) (lf 1335320) (lf 90169349832837) (lf 90169349832837)) (node (lf 10994736874783047434250) (lf 131953475846196) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092016033906830) (lf 1062972118746890278) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2072701) (lf 114358605201420) (lf 2072701) (lf 2072701))) (node (node (lf 10537246859) (lf 983075) (lf 10537246859) (lf 10537246859)) (node (lf 64325524299827) (lf 7527136372163099492404) (lf 64325524299827) (lf 64325524299827)) (node (lf 1892581) (lf 127558314950716) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 936839992964333604) (lf 3178761) (lf 3178761))) (node (node (lf 10182836929063844724740) (lf 7084252365015470014480) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 67623924949035) (lf 12818743391) (lf 67623924949035) (lf 67623924949035)) (node (lf 8255266859) (lf 1062977070374420584) (lf 8255266859) (lf 8255266859)) (node (lf 3473719) (lf 828755794488393770) (lf 3473719) (lf 3473719))) (node (node (lf 86441664369572614215221262) (lf 113255469662232) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15638077639) (lf 105015708942356) (lf 15638077639) (lf 15638077639)) (node (lf 16175194321) (lf 1062924286098554888) (lf 16175194321) (lf 16175194321)) (node (lf 3260777) (lf 8707755016679445807160) (lf 3260777) (lf 3260777)))) (node (node (node (lf 11208417415) (lf 13087211544) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 138550948364346) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 105014769909802) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056879) (lf 114360349671444) (lf 1056879) (lf 1056879))) (node (node (lf 5301985295) (lf 927848737702264884) (lf 5301985295) (lf 5301985295)) (node (lf 101167217918116) (lf 7600923351756606799930) (lf 101167217918116) (lf 101167217918116)) (node (lf 7852597349) (lf 13959422020) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 114360215633956) (lf 3178773) (lf 3178773))) (node (node (lf 18143619751945) (lf 7527136352371890192400) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738221977629) (lf 122604673794056) (lf 35738221977629) (lf 35738221977629)) (node (lf 68727060930637) (lf 8707493781512778776584) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473729) (lf 7453376411968333201450) (lf 3473729) (lf 3473729))) (node (node (lf 2214830097) (lf 119857237147676) (lf 2214830097) (lf 2214830097)) (node (lf 58829979607051) (lf 14965948436) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577880243) (lf 738667308729532428) (lf 16577880243) (lf 16577880243)) (node (lf 3309941) (lf 7785185340) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 114362765885508) (lf 1106053)) (node (lf 1466531) (lf 864776896805077020) (lf 1466531) (lf 1466531)) (node (lf 42336231399437) (lf 909832139095752740) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880247) (lf 801717707270930444) (lf 16577880247) (lf 16577880247))) (node (node (lf 2885804043) (lf 13087653934) (lf 2885804043) (lf 2885804043)) (node (lf 1974417) (lf 14630518874) (lf 1974417) (lf 1974417)) (node (lf 16980336797) (lf 105015709040696) (lf 16980336797) (lf 16980336797)) (node (lf 9445859000902036996286) (lf 1062950674377408532) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14026940559) (lf 1135012670153392192) (lf 14026940559) (lf 14026940559)) (node (lf 135801968418967) (lf 1080969471202164800) (lf 135801968418967) (lf 135801968418967)) (node (lf 6912794663) (lf 1062972120894373958) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 8707908128071660404772) (lf 3178789) (lf 3178789))) (node (node (lf 14698111123) (lf 16107044888) (lf 14698111123) (lf 14698111123)) (node (lf 12953526433) (lf 860277698176778252) (lf 12953526433) (lf 12953526433)) (node (lf 7584211023) (lf 8707628889501600137224) (lf 7584211023) (lf 7584211023)) (node (lf 3490127) (lf 97864319991858) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1409359877) (lf 878297594512916496) (lf 8707908146763358076998) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 11677646894) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 43435743043599) (lf 1004403883113906214) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255266907) (lf 891789696731480076) (lf 8255266907) (lf 8255266907))) (node (node (lf 15944059559947) (lf 1335382) (lf 15944059559947) (lf 15944059559947)) (node (lf 6863008549520194945170) (lf 918829987938271278) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1585337444088922144) (lf 12818350140) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3162371) (lf 1062958370958917652) (lf 3162371) (lf 3162371))) (node (node (lf 5570453523) (lf 131954482479200) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023577) (lf 138546787582048) (lf 66524816023577) (lf 66524816023577)) (node (lf 1621361843598311524) (lf 13959594047) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3326251) (lf 936857585284857894) (lf 3326251) (lf 3326251))) (node (node (lf 10478020867438799912972) (lf 1135009369000722456) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 56630687948871) (lf 1062954524816015372) (lf 56630687948871) (lf 56630687948871)) (node (lf 8855513644349823500462) (lf 114358336585736) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473761) (lf 101159633649720) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2617319431) (lf 107214866432024) (lf 2617319431) (lf 2617319431)) (node (lf 12550758539) (lf 112162400469046) (lf 12550758539) (lf 12550758539)) (node (lf 16174948557) (lf 860288695306485802) (lf 16174948557) (lf 16174948557)) (node (lf 70926889558077) (lf 76973599244300) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10537246853) (lf 16912769148) (lf 10537246853) (lf 10537246853)) (node (lf 33538930286629) (lf 864790092555223092) (lf 33538930286629) (lf 33538930286629)) (node (lf 1876131) (lf 129757338239036) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 6789203550022498926628) (lf 3293449) (lf 3293449))) (node (node (lf 1677910035) (lf 102264245534736) (lf 1677910035) (lf 1677910035)) (node (lf 138001260044443) (lf 122604673466376) (lf 138001260044443) (lf 138001260044443)) (node (lf 15906726091) (lf 129755190820972) (lf 15906726091) (lf 15906726091)) (node (lf 3391803) (lf 8707691958588081111082) (lf 3391803) (lf 3391803))) (node (node (lf 1564833) (lf 119853210615832) (lf 1564833) (lf 1564833)) (node (lf 1712265) (lf 6375833620) (lf 1712265) (lf 1712265)) (node (lf 17248952553) (lf 738667307118788620) (lf 17248952553) (lf 17248952553)) (node (lf 3309933) (lf 1044949475108126776) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1122313) (lf 13087506460) (lf 1122313) (lf 1122313)) (node (lf 11142112669538808283150) (lf 119859653066816) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1794139) (lf 97862910705714) (lf 1794139) (lf 1794139)) (node (lf 974959) (lf 93463052107796) (lf 974959) (lf 974959))) (node (node (lf 11745222795) (lf 1080962877555081268) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 918836585008037946) (lf 1499191) (lf 1499191)) (node (lf 7315693637) (lf 14965948484) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 891802890871013412) (lf 3326229) (lf 3326229))) (node (node (lf 10330428900450345598996) (lf 837755296490422296) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11658630518499585720348) (lf 1004411577682149384) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 13429788193594314408012) (lf 74770817384456) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3178821) (lf 909820591002435626) (lf 3178821) (lf 3178821))) (node (node (lf 4362346521) (lf 138548935098396) (lf 4362346521) (lf 4362346521)) (node (lf 99740291233316286277107722) (lf 7785144340) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727597867109) (lf 8707601870102859120652) (lf 68727597867109) (lf 68727597867109)) (node (lf 3424633) (lf 108859436351548) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597573) (lf 107214061027363) (lf 13959315524) (lf 1597573)) (node (lf 1315106069256880132) (lf 918820092333621276) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1495254455082893324) (lf 122609506484260) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 70926621122665) (lf 7453313345080875483148) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5033517067) (lf 13087719478) (lf 5033517067) (lf 5033517067)) (node (lf 63225878470707) (lf 983136) (lf 63225878470707) (lf 63225878470707)) (node (lf 16980222109) (lf 1004413779926663224) (lf 16980222109) (lf 16980222109)) (node (lf 8658067553) (lf 111055640952852) (lf 8658067553) (lf 8658067553))) (node (node (lf 14026940553) (lf 112156629106723) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651826838) (lf 1135012667536113728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15638257831) (lf 1044946177043005514) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 7453250308979743342630) (lf 3309861) (lf 3309861))) (node (node (lf 8043618171440365453450) (lf 927837185984806936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565315) (lf 860285394758287372) (lf 565315) (lf 565315)) (node (lf 7449927759) (lf 7453286321284087955464) (lf 7449927759) (lf 7449927759)) (node (lf 3342675) (lf 97862038356018) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2483134469) (lf 107212048089104) (lf 8707908148962381332554) (lf 2483134469)) (node (lf 819750800901554310) (lf 11677925422) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912858300615) (lf 122606687125542) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980599003) (lf 1044912086343778316) (lf 16980599003) (lf 16980599003))) (node (node (lf 42332338626565) (lf 786467) (lf 42332338626565) (lf 42332338626565)) (node (lf 8929061901273685835922) (lf 7084369478396991160372) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 942181) (lf 111057050353724) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 13959315476) (lf 3227907) (lf 3227907))) (node (node (lf 15944596496403) (lf 131954482544752) (lf 15944596496403) (lf 15944596496403)) (node (lf 105565532897460) (lf 122606552866852) (lf 105565532897460) (lf 105565532897460)) (node (lf 131957033582820) (lf 127550328922194) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522863) (lf 114360350310438) (lf 3522863) (lf 3522863))) (node (node (lf 270359) (lf 105559559241752) (lf 270359) (lf 270359)) (node (lf 12027664488512300269574) (lf 122604942688268) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13577380161132323242088) (lf 74774575808520) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162467) (lf 101162854875192) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4764917767) (lf 112163272884248) (lf 4764917767) (lf 4764917767)) (node (lf 1400973) (lf 138550679928886) (lf 1400973) (lf 1400973)) (node (lf 50033618214931) (lf 105014769516586) (lf 50033618214931) (lf 50033618214931)) (node (lf 14020102025499227619388) (lf 801730896981164052) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1171471) (lf 878301994572759086) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 8855355988668131672116) (lf 64325255864357) (lf 64325255864357)) (node (lf 1892515) (lf 14966227004) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 801730901410463780) (lf 3293453) (lf 3293453))) (node (node (lf 3691175955) (lf 9664380944) (lf 3691175955) (lf 3691175955)) (node (lf 1126004372998013082) (lf 860280996443275272) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16846250187) (lf 6051162634893771505672) (lf 16846250187) (lf 16846250187)) (node (lf 3178813) (lf 1044928579018129450) (lf 3178813) (lf 3178813))) (node (node (lf 1564827) (lf 1135039055815114776) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 14965833748) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 828739301008375820) (lf 1990771) (lf 1990771)) (node (lf 3375473) (lf 8707908139066776682552) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9739988966106397196292) (lf 837759151358033948) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745452175) (lf 138551351017536) (lf 11745452175) (lf 11745452175)) (node (lf 12765696389844703002698) (lf 891817741525762098) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2105591) (lf 93466273333268) (lf 2105591) (lf 2105591))) (node (node (lf 13892968591) (lf 1080963977066709046) (lf 13892968591) (lf 13892968591)) (node (lf 65424633258023) (lf 9298239979323086733370) (lf 65424633258023) (lf 65424633258023)) (node (lf 6778560549) (lf 129755190755396) (lf 6778560549) (lf 6778560549)) (node (lf 3244315) (lf 1062939679261229092) (lf 3244315) (lf 3244315))) (node (node (lf 3959660571) (lf 1080949679992307736) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 74773166702600) (lf 516155) (lf 516155)) (node (lf 16980484331) (lf 74774575480840) (lf 16980484331) (lf 16980484331)) (node (lf 3293509) (lf 1062942978333311018) (lf 3293509) (lf 3293509))) (node (node (lf 6510092321) (lf 7527082315773431414812) (lf 6510092321) (lf 6510092321)) (node (lf 120410282221707) (lf 860278799299035172) (lf 120410282221707) (lf 120410282221707)) (node (lf 13724936103172250681396) (lf 6789167508031340363788) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3187075) (lf 13959315516) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 129749620506684) (lf 155653)) (node (lf 303139) (lf 7527109337371195686940) (lf 303139) (lf 303139)) (node (lf 8634058124478226456770) (lf 860288694903832612) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8121147507) (lf 6789203536828359393292) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731907717) (lf 89620667432988) (lf 9731907717) (lf 9731907717)) (node (lf 1581231) (lf 13691191372) (lf 1581231) (lf 1581231)) (node (lf 16846119067) (lf 122607492546610) (lf 16846119067) (lf 16846119067)) (node (lf 2056431) (lf 97862038208532) (lf 2056431) (lf 2056431))) (node (node (lf 10035172900632860393480) (lf 1080966176089964602) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107957911) (lf 9298077853035035983936) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892455) (lf 14966227012) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 936859784173928484) (lf 3522845) (lf 3522845))) (node (node (lf 6107389979) (lf 12482723864) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 1062972116733624328) (lf 1564855) (lf 1564855)) (node (lf 16980484325) (lf 8707601867903835865096) (lf 16980484325) (lf 16980484325)) (node (lf 3293511) (lf 828760195756130354) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204363) (lf 119859854393379) (lf 129749620506692) (lf 1204363)) (node (lf 1026919682161262724) (lf 1134992876326813724) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13758980237) (lf 1062954526426628132) (lf 13758980237) (lf 13758980237)) (node (lf 13872528070710125199416) (lf 828739305035202572) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 11476787339) (lf 12885450816) (lf 11476787339) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 6862999539014284247086) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 778327) (lf 122607895199800) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 108856349327380) (lf 8657969249) (lf 8657969249))) (node (node (lf 1812111379) (lf 119859854393430) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136309) (lf 112158239883340) (lf 66524279136309) (lf 66524279136309)) (node (lf 15503777959) (lf 13960208466) (lf 15503777959) (lf 15503777959)) (node (lf 3260711) (lf 91264028999718) (lf 3260711) (lf 3260711))) (node (node (lf 18143888187405) (lf 98962489376792) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663171) (lf 122604942295052) (lf 1663171) (lf 1663171)) (node (lf 16175194343) (lf 828737102253850632) (lf 16175194343) (lf 16175194343)) (node (lf 3359067) (lf 114361155338290) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9463472261) (lf 107212048367632) (lf 129756331671660) (lf 9463472261)) (node (lf 1400875) (lf 112162266251316) (lf 1400875) (lf 1400875)) (node (lf 8191291231262545068174) (lf 122606687240230) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846250171) (lf 936859782563315724) (lf 16846250171) (lf 16846250171))) (node (node (lf 9887797112474236461066) (lf 16107462768) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 64325255864371) (lf 837768492509249588) (lf 64325255864371) (lf 64325255864371)) (node (lf 942187) (lf 6376013884) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 1062977062656868372) (lf 3350935) (lf 3350935))) (node (node (lf 83417800140907063963435012) (lf 79170608758800) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33539064487979) (lf 122608834625599) (lf 33539064487979) (lf 33539064487979)) (node (lf 7449960523) (lf 7785406546) (lf 7449960523) (lf 7449960523)) (node (lf 3326259) (lf 8560090984400371990570) (lf 3326259) (lf 3326259))) (node (node (lf 516123) (lf 981896874993221656) (lf 516123) (lf 516123)) (node (lf 15503777927) (lf 105014769303572) (lf 15503777927) (lf 15503777927)) (node (lf 1657395039200706664) (lf 74774575874056) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3342691) (lf 1062950674377506872) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355786375) (lf 13087014936) (lf 13355786375) (lf 13355786375)) (node (lf 1941645) (lf 12483035194) (lf 1941645) (lf 1941645)) (node (lf 12470512451469747699730) (lf 1044940128319766570) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140754468946156) (lf 90167738400788) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 3154239499) (lf 107214061436974) (lf 3154239499) (lf 3154239499)) (node (lf 64324987297813) (lf 864791192066850870) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929278100447367282850) (lf 111063492804676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 828752499174735908) (lf 3457297) (lf 3457297))) (node (node (lf 12282159239) (lf 138548129792016) (lf 12282159239) (lf 12282159239)) (node (lf 33539064504349) (lf 74771019038728) (lf 33539064504349) (lf 33539064504349)) (node (lf 68727060930667) (lf 630578719186059272) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375425) (lf 1044928579018194986) (lf 3375425) (lf 3375425))) (node (node (lf 8191210140627507527822) (lf 105563585773596) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829979639883) (lf 14966980628) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986896979) (lf 1062926485121302540) (lf 7986896979) (lf 7986896979)) (node (lf 3178869) (lf 5503483964) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 548875) (lf 3408255) (lf 909835981346619460) (lf 548875)) (node (lf 1351843) (lf 9297996768450533867548) (lf 1351843) (lf 1351843)) (node (lf 8634058124478159274122) (lf 90166329376804) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896951) (lf 801717704989229068) (lf 7986896951) (lf 7986896951))) (node (node (lf 1812045835) (lf 11677319203) (lf 1812045835) (lf 1812045835)) (node (lf 16174669969) (lf 786518) (lf 16174669969) (lf 16174669969)) (node (lf 1794205) (lf 105015306780722) (lf 1794205) (lf 1794205)) (node (lf 2023647) (lf 101159633616916) (lf 2023647) (lf 2023647))) (node (node (lf 1224996691971768328) (lf 105564055797824) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135802102669463) (lf 105559559422016) (lf 135802102669463) (lf 135802102669463)) (node (lf 7047274535) (lf 122608834723910) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 1044949473765949476) (lf 3473695) (lf 3473695))) (node (node (lf 12550643867) (lf 704536) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288241696) (lf 122604674252808) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1957999) (lf 765686707470549000) (lf 1957999) (lf 1957999)) (node (lf 3359055) (lf 97862038290482) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7158066364012550996100) (lf 878287698908119056) (lf 129750157590596) (lf 7158066364012550996100)) (node (lf 56628540137479) (lf 105564793733166) (lf 56628540137479) (lf 56628540137479)) (node (lf 1062963875027697804) (lf 860285396503117862) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8389615675) (lf 1044912086343712780) (lf 8389615675) (lf 8389615675))) (node (node (lf 13624500363) (lf 13690830915) (lf 13624500363) (lf 13624500363)) (node (lf 102816485367955) (lf 7600923345159537033262) (lf 102816485367955) (lf 102816485367955)) (node (lf 193522637217886) (lf 105015709433912) (lf 193522637217886) (lf 193522637217886)) (node (lf 17249050817) (lf 127550328700948) (lf 17249050817) (lf 17249050817))) (node (node (lf 5570224147) (lf 119859854442586) (lf 5570224147) (lf 5570224147)) (node (lf 35737953542169) (lf 119853210615894) (lf 35737953542169) (lf 35737953542169)) (node (lf 66528037642341) (lf 129756331606079) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195179) (lf 91267250225190) (lf 3195179) (lf 3195179))) (node (node (lf 10477894764999764770828) (lf 100063611633688) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1459221259480481796) (lf 122604942409740) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911055) (lf 74771354583048) (lf 16040911055) (lf 16040911055)) (node (lf 3375457) (lf 1062947375842738226) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1105927) (lf 548888) (lf 1105927) (lf 1105927)) (node (lf 10994736881380117200906) (lf 12080578612) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14027448525) (lf 105014501474342) (lf 14027448525) (lf 14027448525)) (node (lf 68727732084845) (lf 1044949472155336716) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13758472331) (lf 983107) (lf 13758472331) (lf 13758472331)) (node (lf 29140480991253) (lf 864790090273521716) (lf 29140480991253) (lf 29140480991253)) (node (lf 1925349) (lf 129749620351036) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 6789167521225479897124) (lf 3211529) (lf 3211529))) (node (node (lf 10182836931262867980292) (lf 95667175669776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124558541550665754) (lf 860264503768612872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7181262891) (lf 127556167565416) (lf 7181262891) (lf 7181262891)) (node (lf 3506487) (lf 7453313361573549899818) (lf 3506487) (lf 3506487))) (node (node (lf 1319067) (lf 113256140750872) (lf 1319067) (lf 1319067)) (node (lf 1908935) (lf 122607894986772) (lf 1908935) (lf 1908935)) (node (lf 16175177961) (lf 74774575988744) (lf 16175177961) (lf 16175177961)) (node (lf 3309929) (lf 936859785516105784) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13355901063) (lf 10469269532) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 112163071557696) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426781003799) (lf 122606955954218) (lf 65426781003799) (lf 65426781003799)) (node (lf 1007735) (lf 1062940778772611092) (lf 1007735) (lf 1007735))) (node (node (lf 9731956875) (lf 981891933230809140) (lf 9731956875) (lf 9731956875)) (node (lf 12349513906) (lf 864793389479493690) (lf 12349513906) (lf 12349513906)) (node (lf 7047258181) (lf 14966980676) (lf 7047258181) (lf 7047258181)) (node (lf 3227925) (lf 1044925280483246116) (lf 3227925) (lf 3227925))) (node (node (lf 31338296188949) (lf 864770299735310352) (lf 31338296188949) (lf 31338296188949)) (node (lf 68723839311925) (lf 105012487815176) (lf 68723839311925) (lf 68723839311925)) (node (lf 110016824881924623630630988) (lf 630578722407284744) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3506497) (lf 936859784576581674) (lf 3506497) (lf 3506497))) (node (node (lf 4362346525) (lf 10469769244) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233317385855918146) (lf 127558314950676) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846315699) (lf 738667309266403340) (lf 16846315699) (lf 16846315699)) (node (lf 3342709) (lf 909835981346619452) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1044946171204288580) (lf 1138821)) (node (lf 1351717) (lf 8855301932278463594524) (lf 1351717) (lf 1351717)) (node (lf 59928551710733) (lf 1004413778584485924) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781943) (lf 828739301277106188) (lf 16577781943) (lf 16577781943))) (node (node (lf 5033287691) (lf 12080021539) (lf 5033287691) (lf 5033287691)) (node (lf 131954281660560) (lf 131956025983066) (lf 131954281660560) (lf 131954281660560)) (node (lf 2072781) (lf 101161445654584) (lf 2072781) (lf 2072781)) (node (lf 2105473) (lf 101162854842388) (lf 2105473) (lf 2105473))) (node (node (lf 9731940489) (lf 927853686511222860) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 105561170116672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16040927463) (lf 108859436556358) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 1044925281288912932) (lf 3195173) (lf 3195173))) (node (node (lf 12550627467) (lf 983064) (lf 12550627467) (lf 12550627467)) (node (lf 17248559289) (lf 1004392886252634124) (lf 17248559289) (lf 17248559289)) (node (lf 7584210991) (lf 765686711228645384) (lf 7584210991) (lf 7584210991)) (node (lf 3539279) (lf 891810587452407858) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2483101701) (lf 878300893047848976) (lf 1062958371496099910) (lf 2483101701)) (node (lf 100617059360903) (lf 119858445107246) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028197556239) (lf 105014501015590) (lf 61028197556239) (lf 61028197556239)) (node (lf 8255135803) (lf 909804095509397516) (lf 8255135803) (lf 8255135803))) (node (node (lf 42332338626571) (lf 1597526) (lf 42332338626571) (lf 42332338626571)) (node (lf 8929061901273753084066) (lf 927837187193028654) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1585337444088922144) (lf 6375899196) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3187075) (lf 108859436351508) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 10939727968) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 1135039055815180400) (lf 106115288719541) (lf 106115288719541)) (node (lf 1621361844068098148) (lf 13960208500) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3359023) (lf 8707755006783841157158) (lf 3359023) (lf 3359023))) (node (node (lf 10537361549) (lf 927847081589604376) (lf 10537361549) (lf 10537361549)) (node (lf 47834057990151) (lf 1062972117002059788) (lf 47834057990151) (lf 47834057990151)) (node (lf 1974385) (lf 74772294107144) (lf 1974385) (lf 1974385)) (node (lf 3490145) (lf 114361557811256) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4764803079) (lf 105564055535640) (lf 4764803079) (lf 4764803079)) (node (lf 15772115115) (lf 12214599734) (lf 15772115115) (lf 15772115115)) (node (lf 14027432081) (lf 93462716710954) (lf 14027432081) (lf 14027432081)) (node (lf 70926889492541) (lf 8707908114877520871436) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 13758472325) (lf 16912449603) (lf 13758472325) (lf 13758472325)) (node (lf 33538930286613) (lf 9298023803242437673012) (lf 33538930286613) (lf 33538930286613)) (node (lf 1925351) (lf 7785144380) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 801730897652367396) (lf 3326217) (lf 3326217))) (node (node (lf 1677910023) (lf 105562780467216) (lf 1677910023) (lf 1677910023)) (node (lf 855786745484361882) (lf 860277697908342792) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15906726059) (lf 129750157590623) (lf 15906726059) (lf 15906726059)) (node (lf 3440955) (lf 93463052255274) (lf 3440955) (lf 3440955))) (node (node (lf 1826977) (lf 131948912312344) (lf 1826977) (lf 1826977)) (node (lf 15638077577) (lf 14965768212) (lf 15638077577) (lf 15638077577)) (node (lf 16175145169) (lf 747674506507747340) (lf 16175145169) (lf 16175145169)) (node (lf 3342701) (lf 1062963873617641528) (lf 3342701) (lf 3342701)))) (node (node (node (lf 13745036271623) (lf 878297595318222876) (lf 13745036271623) (lf 13745036271623)) (node (lf 11142328850567594852366) (lf 12885688384) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 67626072694859) (lf 97861098790962) (lf 67626072694859) (lf 67626072694859)) (node (lf 909375) (lf 909820588183601172) (lf 909375) (lf 909375))) (node (node (lf 13892706443) (lf 918841538581725238) (lf 13892706443) (lf 13892706443)) (node (lf 31339772796967) (lf 9298077849736501100602) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315693605) (lf 127556167467076) (lf 7315693605) (lf 7315693605)) (node (lf 3375385) (lf 909817289648930852) (lf 3375385) (lf 3375385))) (node (node (lf 10330428900450345598984) (lf 864776894657298456) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11658900736126696718364) (lf 1004413776705437704) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 13429788191944845590604) (lf 74771354255368) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3195205) (lf 1044949474168602666) (lf 3195205) (lf 3195205))) (node (node (lf 6509830169) (lf 6715425576528734748700) (lf 6509830169) (lf 6509830169)) (node (lf 120410416455883) (lf 12818743316) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727597867061) (lf 747674507984289804) (lf 68727597867061) (lf 68727597867061)) (node (lf 3449251) (lf 1044946171204288572) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 107214463729699) (lf 127557308317764) (lf 1138823)) (node (lf 10773348927598900822020) (lf 9298077833243826683932) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14027432139) (lf 105014366978084) (lf 14027432139) (lf 14027432139)) (node (lf 66528306077753) (lf 936849886958518284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9597722763) (lf 12483584058) (lf 9597722763) (lf 9597722763)) (node (lf 63225878437907) (lf 16912449632) (lf 63225878437907) (lf 63225878437907)) (node (lf 138553096503452) (lf 114362028589112) (lf 138553096503452) (lf 138553096503452)) (node (lf 8658067521) (lf 13959135252) (lf 8658067521) (lf 8658067521))) (node (node (lf 14027071633) (lf 112161125564492) (lf 14027071633) (lf 14027071633)) (node (lf 9076653868811560468630) (lf 927853679867445324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16040911047) (lf 1044957722653294666) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 936842192121839654) (lf 3326245) (lf 3326245))) (node (node (lf 1286173) (lf 95663954444312) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 860288693293219852) (lf 581699) (lf 581699)) (node (lf 7449927727) (lf 801715505965973512) (lf 7449927727) (lf 7449927727)) (node (lf 3359063) (lf 1044932977064706098) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630618117) (lf 89619862126608) (lf 1044946172009840714) (lf 4630618117)) (node (lf 1035927981531652258) (lf 138550143057966) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912858300559) (lf 1004411579695415334) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980598971) (lf 1062926485121695756) (lf 16980598971) (lf 16980598971))) (node (node (lf 42333143965709) (lf 1335392) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482805) (lf 819754096281436212) (lf 1482805) (lf 1482805)) (node (lf 876647) (lf 122609103093820) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 127557308317716) (lf 3260675) (lf 3260675))) (node (node (lf 29138736029715) (lf 702640708586242064) (lf 29138736029715) (lf 29138736029715)) (node (lf 12416630964) (lf 122606687084582) (lf 12416630964) (lf 12416630964)) (node (lf 1925227) (lf 127558314950738) (lf 1925227) (lf 1925227)) (node (lf 3162419) (lf 801734196187250730) (lf 3162419) (lf 3162419))) (node (node (lf 270351) (lf 1080969471201902616) (lf 270351) (lf 270351)) (node (lf 12027736546106338197510) (lf 105014366601236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13577380161132323242088) (lf 909801896486141960) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195235) (lf 909828284765208632) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4765048839) (lf 113262784528408) (lf 4765048839) (lf 4765048839)) (node (lf 1941675) (lf 105565599039546) (lf 1941675) (lf 1941675)) (node (lf 63227757748243) (lf 93464864260138) (lf 63227757748243) (lf 63227757748243)) (node (lf 14020102025499227553852) (lf 828752495148040212) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1140973579) (lf 878304193596047406) (lf 1140973579) (lf 1140973579)) (node (lf 64325255864341) (lf 1080962874132398132) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990891) (lf 108864469516356) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 828752495416639524) (lf 3326221) (lf 3326221))) (node (node (lf 5838659603) (lf 119856431841296) (lf 5838659603) (lf 5838659603)) (node (lf 9224227823600260169882) (lf 1004396184519131144) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16846250155) (lf 6272523563778688778248) (lf 16846250155) (lf 16846250155)) (node (lf 3244349) (lf 1062942977796046890) (lf 3244349) (lf 3244349))) (node (node (lf 1826971) (lf 95667980976156) (lf 1826971) (lf 1826971)) (node (lf 50033081294923) (lf 122608834625556) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986913395) (lf 76969840640012) (lf 7986913395) (lf 7986913395)) (node (lf 3457393) (lf 1062950674914705464) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1188959098322862084) (lf 878304192388087836) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11745419407) (lf 113263388508236) (lf 11745419407) (lf 11745419407)) (node (lf 12765696389844703002650) (lf 1004411580500721714) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105583) (lf 828760191729549332) (lf 2105583) (lf 2105583))) (node (node (lf 7600842263877932630150) (lf 864793393975787578) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855654) (lf 1135009369001230394) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15906709733) (lf 129749620613188) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 90167738662948) (lf 3375389) (lf 3375389))) (node (node (lf 6107144219) (lf 1134992876326060056) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 122604673974280) (lf 516151) (lf 516151)) (node (lf 15906726093) (lf 6789140484234552836104) (lf 15906726093) (lf 15906726093)) (node (lf 3342661) (lf 828760191998033970) (lf 3342661) (lf 3342661))) (node (node (lf 10805813393) (lf 810733700605444124) (lf 10805813393) (lf 10805813393)) (node (lf 129206375243915) (lf 1004393987374891044) (lf 129206375243915) (lf 129206375243915)) (node (lf 13724918087124272316468) (lf 765688907030675468) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3219847) (lf 127557308317756) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 1062977062656868412) (lf 286725)) (node (lf 319523) (lf 837755299040804892) (lf 319523) (lf 319523)) (node (lf 8043708269824413548682) (lf 105014366797860) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147495) (lf 801717703512834060) (lf 8121147495) (lf 8121147495))) (node (node (lf 79174032212100) (lf 107212853477404) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433745) (lf 138552156323916) (lf 1433745) (lf 1433745)) (node (lf 1126021967331803290) (lf 1044940128856637490) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056415) (lf 1062947375842476052) (lf 2056415) (lf 2056415))) (node (node (lf 1224988445433233416) (lf 107214866939962) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135802102669491) (lf 927847082797678656) (lf 135802102669491) (lf 135802102669491)) (node (lf 7449944167) (lf 1004413780866187334) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 8560199067492894195748) (lf 3359007) (lf 3359007))) (node (node (lf 85232590957988797898440714) (lf 12885426200) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564847) (lf 74774575833096) (lf 1564847) (lf 1564847)) (node (lf 15906676941) (lf 747672308961034248) (lf 15906676941) (lf 15906676941)) (node (lf 3342663) (lf 97861098766386) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335435) (lf 13087211555) (lf 7785300036) (lf 1335435)) (node (lf 1368103) (lf 98967723868206) (lf 1368103) (lf 1368103)) (node (lf 15906513101) (lf 105014367256612) (lf 15906513101) (lf 15906513101)) (node (lf 2056315) (lf 76970377838604) (lf 2056315) (lf 2056315))) (node (node (lf 13624270987) (lf 13087801408) (lf 13624270987) (lf 13624270987)) (node (lf 102816619602099) (lf 7084360467899201519662) (lf 102816619602099) (lf 102816619602099)) (node (lf 778319) (lf 1044940129259290680) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 111055641018388) (lf 8657969217) (lf 8657969217))) (node (node (lf 3422724115) (lf 13087014998) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 1135019264605683788) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076870068535266164902) (lf 13959422034) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309863) (lf 891803990382575654) (lf 3309863) (lf 3309863))) (node (node (lf 33537319477269) (lf 98964099989528) (lf 33537319477269) (lf 33537319477269)) (node (lf 1459221259950268482) (lf 909832137485139980) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 16175194319) (lf 828737102790721544) (lf 16175194319) (lf 16175194319)) (node (lf 3391835) (lf 1062963873214988338) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074084997) (lf 107212852920344) (lf 129750157590610) (lf 11074084997)) (node (lf 32438747488267) (lf 119858847760436) (lf 32438747488267) (lf 32438747488267)) (node (lf 8781650092566125297806) (lf 1044940128051331110) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846119099) (lf 8560199054298754662412) (lf 16846119099) (lf 16846119099))) (node (node (lf 9887797112474035109892) (lf 16107044931) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 33538661834789) (lf 837768493180338228) (lf 33538661834789) (lf 33538661834789)) (node (lf 876579) (lf 14965948476) (lf 876579) (lf 876579)) (node (lf 3482023) (lf 127551134302228) (lf 3482023) (lf 3482023))) (node (node (lf 10182728842672787832836) (lf 79171279847440) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064422427) (lf 14966980671) (lf 33539064422427) (lf 33539064422427)) (node (lf 7449960491) (lf 14966227026) (lf 7449960491) (lf 7449960491)) (node (lf 3359031) (lf 801734199945347114) (lf 3359031) (lf 3359031))) (node (node (lf 188431) (lf 112156629106712) (lf 188431) (lf 188431)) (node (lf 1035941177349128326) (lf 122606955347988) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194349) (lf 8707773004689676255240) (lf 16175194349) (lf 16175194349)) (node (lf 3178857) (lf 101162854940728) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208351879) (lf 131952334995480) (lf 11208351879) (lf 11208351879)) (node (lf 15906152589) (lf 131953878499386) (lf 15906152589) (lf 15906152589)) (node (lf 12470512453668770955282) (lf 1044957720505810986) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1056891) (lf 91263491948564) (lf 1056891) (lf 1056891))) (node (node (lf 5301723147) (lf 1080971124630487086) (lf 5301723147) (lf 5301723147)) (node (lf 101716973740197) (lf 100063611977782) (lf 101716973740197) (lf 101716973740197)) (node (lf 1876069) (lf 122609103093828) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 90164517371940) (lf 3490065) (lf 3490065))) (node (node (lf 13745439023113) (lf 7527082309176361648144) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723570860085) (lf 105012487749640) (lf 68723570860085) (lf 68723570860085)) (node (lf 68726792478797) (lf 7453115184498247565320) (lf 68726792478797) (lf 68726792478797)) (node (lf 3408193) (lf 1062942977796112426) (lf 3408193) (lf 3408193))) (node (node (lf 1318945) (lf 112160655638556) (lf 1318945) (lf 1318945)) (node (lf 50033081278475) (lf 12818464788) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986896947) (lf 76973598736396) (lf 7986896947) (lf 7986896947)) (node (lf 3195253) (lf 127550328700988) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 286739) (lf 3441023) (lf 1062958370958917700) (lf 286739)) (node (lf 1368227) (lf 7527136358968959959068) (lf 1368227) (lf 1368227)) (node (lf 1679437) (lf 122606552907812) (lf 1679437) (lf 1679437)) (node (lf 7986798647) (lf 8560090967907697573900) (lf 7986798647) (lf 7986798647))) (node (node (lf 2885787659) (lf 11678277678) (lf 2885787659) (lf 2885787659)) (node (lf 1581201) (lf 16107044950) (lf 1581201) (lf 1581201)) (node (lf 16980336845) (lf 122607492825138) (lf 16980336845) (lf 16980336845)) (node (lf 1958111) (lf 114361557778452) (lf 1958111) (lf 1958111))) (node (node (lf 79724190736521) (lf 1080969474624847936) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617327796375) (lf 981890278326222912) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986798663) (lf 1044943978019749958) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 1062963872275464228) (lf 3490079) (lf 3490079))) (node (node (lf 14698127515) (lf 14630469656) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705601568) (lf 105012755857420) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584211051) (lf 765686708007419912) (lf 7584211051) (lf 7584211051)) (node (lf 3408207) (lf 1044932977064640562) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1089541) (lf 10939924496) (lf 1044949476047650886) (lf 1089541)) (node (lf 10847144907794593103878) (lf 112161863598126) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 1004400584578973734) (lf 1695823) (lf 1695823)) (node (lf 8255332443) (lf 1062926485121630220) (lf 8255332443) (lf 8255332443))) (node (node (lf 7453250302387237781643) (lf 13691805772) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213615283) (lf 864786792409727022) (lf 133603213615283) (lf 133603213615283)) (node (lf 193520556818464) (lf 122607895478328) (lf 193520556818464) (lf 193520556818464)) (node (lf 17248952513) (lf 129749620391956) (lf 17248952513) (lf 17248952513))) (node (node (lf 3422773267) (lf 119859854639194) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023605) (lf 131949449314400) (lf 66524816023605) (lf 66524816023605)) (node (lf 13282196226605860044900) (lf 129756332286060) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244331) (lf 909818389160558630) (lf 3244331) (lf 3244331))) (node (node (lf 10478020867438799962132) (lf 864793387331960856) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11953940561512599404548) (lf 1044940126306500620) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911023) (lf 891787497708158984) (lf 16040911023) (lf 16040911023)) (node (lf 3408225) (lf 8707908135768241799218) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1006706695) (lf 1597464) (lf 1006706695) (lf 1006706695)) (node (lf 12550791339) (lf 138550545711156) (lf 12550791339) (lf 12550791339)) (node (lf 16174948559) (lf 122606687518758) (lf 16174948559) (lf 16174948559)) (node (lf 68727732084797) (lf 1062963870664851468) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10537279629) (lf 1597560) (lf 10537279629) (lf 10537279629)) (node (lf 64324987412517) (lf 864790090944610356) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990885) (lf 129755190755388) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 7453250307880231714852) (lf 3227913) (lf 3227913))) (node (node (lf 10182836931263069331460) (lf 98965710602256) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 94905178124558541550600218) (lf 1004379691844468744) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040960235) (lf 127551134302303) (lf 16040960235) (lf 16040960235)) (node (lf 3522871) (lf 936849888971784234) (lf 3522871) (lf 3522871))) (node (node (lf 1319063) (lf 6443155480) (lf 1319063) (lf 1319063)) (node (lf 1630345) (lf 4228349972) (lf 1630345) (lf 1630345)) (node (lf 17248952557) (lf 8707908112678497615880) (lf 17248952557) (lf 17248952557)) (node (lf 3178861) (lf 8707773031077955321912) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13356032135) (lf 10940022812) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 113262583201856) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248672278) (lf 97860763222066) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007727) (lf 828755793682972692) (lf 1007727) (lf 1007727))) (node (node (lf 9731956871) (lf 98966986031156) (lf 9731956871) (lf 9731956871)) (node (lf 12148162724) (lf 8855301948771138011194) (lf 12148162724) (lf 12148162724)) (node (lf 7047258149) (lf 12818464836) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 1062939679261163556) (lf 3277077) (lf 3277077))) (node (node (lf 31337759285257) (lf 918813495263854608) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311901) (lf 74773166587912) (lf 68723839311901) (lf 68723839311901)) (node (lf 13429788193594314408036) (lf 738665108095533064) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522881) (lf 8560199070791429079082) (lf 3522881) (lf 3522881))) (node (node (lf 6509830173) (lf 131951865233436) (lf 6509830173) (lf 6509830173)) (node (lf 99739700883462732043010058) (lf 129755190755348) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 137455464243378) (lf 7453223273088327909388) (lf 137455464243378) (lf 137455464243378)) (node (lf 3252619) (lf 114362497417276) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 13086515224) (lf 1062960569982206020) (lf 1204357)) (node (lf 1315079680977813508) (lf 864776898415689756) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 59928551661581) (lf 114360215658532) (lf 59928551661581) (lf 59928551661581)) (node (lf 135805928259766) (lf 828739301813977100) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 2885902347) (lf 12080144436) (lf 2885902347) (lf 2885902347)) (node (lf 1466419) (lf 14630715482) (lf 1466419) (lf 1466419)) (node (lf 1679517) (lf 122607895085112) (lf 1679517) (lf 1679517)) (node (lf 8658067577) (lf 4563894292) (lf 8658067577) (lf 8658067577))) (node (node (lf 14026940557) (lf 112163272966220) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925158) (lf 1135012667535917120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577798375) (lf 122608835002438) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 1062939679798427684) (lf 3227941) (lf 3227941))) (node (node (lf 14698111115) (lf 16912449560) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231119008) (lf 860278797688422412) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449960527) (lf 801715504489578504) (lf 7449960527) (lf 7449960527)) (node (lf 3162451) (lf 909824986230325298) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4630585349) (lf 864780748316999696) (lf 1062963874825601098) (lf 4630585349)) (node (lf 127005875364007) (lf 11677728814) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920488879339945998) (lf 122606687060006) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980599027) (lf 114358605086732) (lf 16980599027) (lf 16980599027))) (node (node (lf 42333143932939) (lf 14631067738) (lf 42333143932939) (lf 42333143932939)) (node (lf 8929043885775664726162) (lf 927837188803641390) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 843877) (lf 14965833788) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 1044946171204288532) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 13087211616) (lf 12013756563) (lf 12013756563)) (node (lf 105565532897460) (lf 105012756471820) (lf 105565532897460) (lf 105565532897460)) (node (lf 16175145191) (lf 13959594079) (lf 16175145191) (lf 16175145191)) (node (lf 3457327) (lf 114360350031910) (lf 3457327) (lf 3457327))) (node (node (lf 10805813389) (lf 105558888153112) (lf 10805813389) (lf 10805813389)) (node (lf 56630687883271) (lf 105012756643852) (lf 56630687883271) (lf 56630687883271)) (node (lf 62129856946281) (lf 1044909887320457224) (lf 62129856946281) (lf 62129856946281)) (node (lf 3514795) (lf 1044936275599523896) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764852231) (lf 112155286593560) (lf 4764852231) (lf 4764852231)) (node (lf 8633913991695749628042) (lf 131953610063926) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1080978823360118928) (lf 105014769451050) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 68727329366077) (lf 1044912087149379596) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13758603405) (lf 16913031292) (lf 13758603405) (lf 13758603405)) (node (lf 64325524332597) (lf 918833285802065972) (lf 64325524332597) (lf 64325524332597)) (node (lf 1990887) (lf 12818743356) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 801730898189238308) (lf 3178765) (lf 3178765))) (node (node (lf 3691192343) (lf 112159850332176) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998078634) (lf 1004392885984198664) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040943819) (lf 129757338304620) (lf 16040943819) (lf 16040943819)) (node (lf 3506491) (lf 909820588183748650) (lf 3506491) (lf 3506491))) (node (node (lf 1269911) (lf 8053850136) (lf 1269911) (lf 1269911)) (node (lf 1908873) (lf 12818350100) (lf 1908873) (lf 1908873)) (node (lf 17248952529) (lf 765688905285664780) (lf 17248952529) (lf 17248952529)) (node (lf 3211631) (lf 114361558270008) (lf 3211631) (lf 3211631)))) (node (node (node (lf 13745036271621) (lf 878300893853155356) (lf 13745036271621) (lf 13745036271621)) (node (lf 11142328850567594819598) (lf 131954281152576) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033349713947) (lf 105015306387506) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138689183988937637950) (lf 114360618139668) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 11745222791) (lf 107214598225974) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508519) (lf 1080966172667281466) (lf 65424767508519) (lf 65424767508519)) (node (lf 7852564549) (lf 127550328922180) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 114360215699492) (lf 3424537) (lf 3424537))) (node (node (lf 1269787) (lf 918820090991050776) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 122609506254856) (lf 1564735) (lf 1564735)) (node (lf 13429788193594314358860) (lf 114358336258056) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3227973) (lf 1062963872678117418) (lf 3227973) (lf 3227973))) (node (node (lf 4362346513) (lf 6862999529118679597084) (lf 4362346513) (lf 4362346513)) (node (lf 113813212455051) (lf 7785406484) (lf 113813212455051) (lf 113813212455051)) (node (lf 13724936103172250681444) (lf 747674508521160716) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3506553) (lf 1062960569982206012) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204359) (lf 107214597963811) (lf 129756331606084) (lf 1204359)) (node (lf 10773348927598900822020) (lf 9298086840443081441308) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130306155323595) (lf 122606553022500) (lf 130306155323595) (lf 130306155323595)) (node (lf 13872528070710259515448) (lf 828739302753501196) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10403029131) (lf 13087752250) (lf 10403029131) (lf 10403029131)) (node (lf 92484965266054652776169490) (lf 16107110512) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1826911) (lf 114361558097976) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 127550328635412) (lf 8658034801) (lf 8658034801))) (node (node (lf 7674566190327676371080) (lf 112163273048140) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1515577) (lf 112156629188684) (lf 1515577) (lf 1515577)) (node (lf 16040911015) (lf 1062960575552520266) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 8707664934791293583398) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 819754091852234776) (lf 15944730714125) (lf 15944730714125)) (node (lf 614467) (lf 105012756185100) (lf 614467) (lf 614467)) (node (lf 7449731119) (lf 8560090965708674318344) (lf 7449731119) (lf 7449731119)) (node (lf 3424599) (lf 1062947375842623538) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483200005) (lf 107212048171024) (lf 1062960570519355466) (lf 2483200005)) (node (lf 1035923583015338118) (lf 100067638165556) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532717255) (lf 1004413778718703654) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315739) (lf 76973599129612) (lf 16846315739) (lf 16846315739))) (node (node (lf 9887580933094851559428) (lf 786499) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538930286643) (lf 9297978767246163886132) (lf 33538930286643) (lf 33538930286643)) (node (lf 942183) (lf 13959159868) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 129756331606036) (lf 3285391) (lf 3285391))) (node (node (lf 15944596496389) (lf 9663873040) (lf 15944596496389) (lf 15944596496389)) (node (lf 12886417590) (lf 122607895044152) (lf 12886417590) (lf 12886417590)) (node (lf 7449976939) (lf 129749620613202) (lf 7449976939) (lf 7449976939)) (node (lf 3227955) (lf 801734196724121642) (lf 3227955) (lf 3227955))) (node (node (lf 778273) (lf 105561169854488) (lf 778273) (lf 778273)) (node (lf 12027736550504384708614) (lf 122606552645652) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1657386792662171752) (lf 114358336651272) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3228003) (lf 114361557876792) (lf 3228003) (lf 3228003)))) (node (node (node (lf 9597689991) (lf 10939449368) (lf 9597689991) (lf 9597689991)) (node (lf 11476967565) (lf 112162668904506) (lf 11476967565) (lf 11476967565)) (node (lf 63228026183699) (lf 909820588183773226) (lf 63228026183699) (lf 63228026183699)) (node (lf 14020102025498824900668) (lf 90163980304404) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 1140973575) (lf 918841538044854318) (lf 1140973575) (lf 1140973575)) (node (lf 33538661720085) (lf 1135006070466150452) (lf 33538661720085) (lf 33538661720085)) (node (lf 1925315) (lf 108858027065412) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 828752495953510436) (lf 3375377) (lf 3375377))) (node (node (lf 5838659591) (lf 9664462864) (lf 5838659591) (lf 5838659591)) (node (lf 35738222026805) (lf 860285394489851912) (lf 35738222026805) (lf 35738222026805)) (node (lf 15772246187) (lf 6567671468958578475016) (lf 15772246187) (lf 15772246187)) (node (lf 3309885) (lf 93466273480746) (lf 3309885) (lf 3309885))) (node (node (lf 1237135) (lf 98966515908636) (lf 1237135) (lf 1237135)) (node (lf 58829174317131) (lf 111063492804628) (lf 58829174317131) (lf 58829174317131)) (node (lf 8255348851) (lf 76970377510924) (lf 8255348851) (lf 8255348851)) (node (lf 3482023) (lf 108856349327420) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188963496369373188) (lf 864780749122306076) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16040452263) (lf 13690912844) (lf 16040452263) (lf 16040452263)) (node (lf 12765696389844702937114) (lf 909832140035276850) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2105567) (lf 97860561813524) (lf 2105567) (lf 2105567))) (node (node (lf 1187857) (lf 918841538850160698) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 7600977398250670227520) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15638241445) (lf 129757338239044) (lf 15638241445) (lf 15638241445)) (node (lf 3391773) (lf 7453376408669798318116) (lf 3391773) (lf 3391773))) (node (node (lf 3959644179) (lf 11677319192) (lf 3959644179) (lf 3959644179)) (node (lf 516143) (lf 1044940126038065160) (lf 516143) (lf 516143)) (node (lf 16175177957) (lf 738665109706276872) (lf 16175177957) (lf 16175177957)) (node (lf 3162439) (lf 828760192534904882) (lf 3162439) (lf 3162439))) (node (node (lf 12953329821) (lf 810733701276532764) (lf 12953329821) (lf 12953329821)) (node (lf 129207314800843) (lf 860280998322323492) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724936101522781798452) (lf 7453250294686092181516) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3375485) (lf 129756331606076) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 127551134302268) (lf 90119)) (node (lf 352291) (lf 8855274910680699322396) (lf 352291) (lf 352291)) (node (lf 8634004080183119200394) (lf 122606552842276) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147479) (lf 801717704049704972) (lf 8121147479) (lf 8121147479))) (node (node (lf 1138699) (lf 1134992876326117404) (lf 1138699) (lf 1138699)) (node (lf 1974447) (lf 13825212494) (lf 1974447) (lf 1974447)) (node (lf 1794253) (lf 1062954527366152242) (lf 1794253) (lf 1794253)) (node (lf 2056383) (lf 97864319909908) (lf 2056383) (lf 2056383))) (node (node (lf 1224996691971784716) (lf 1135009371618508858) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 101717107859607) (lf 927847084408291392) (lf 101717107859607) (lf 101717107859607)) (node (lf 7986815079) (lf 122609506762822) (lf 7986815079) (lf 7986815079)) (node (lf 3408159) (lf 8707773020082839044132) (lf 3408159) (lf 3408159))) (node (node (lf 10537361555) (lf 13690830872) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 105012488208392) (lf 1581121) (lf 1581121)) (node (lf 16980484301) (lf 6567806576947399835656) (lf 16980484301) (lf 16980484301)) (node (lf 3162443) (lf 891810587452342322) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597579) (lf 107212047581200) (lf 1062977062656868420) (lf 1597579)) (node (lf 30239724199943) (lf 100067235512366) (lf 30239724199943) (lf 30239724199943)) (node (lf 14027432077) (lf 90167738884132) (lf 14027432077) (lf 14027432077)) (node (lf 8389615731) (lf 909804095509331980) (lf 8389615731) (lf 8389615731))) (node (node (lf 11476885643) (lf 13690830883) (lf 11476885643) (lf 11476885643)) (node (lf 100617462112403) (lf 810743596881182766) (lf 100617462112403) (lf 100617462112403)) (node (lf 1827035) (lf 1044957721445335096) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 13959200788) (lf 8657838145) (lf 8657838145))) (node (node (lf 5570207763) (lf 131954482479190) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023607) (lf 1080976068808933452) (lf 66524816023607) (lf 66524816023607)) (node (lf 1908841) (lf 14966980690) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 114360349851686) (lf 3326247) (lf 3326247))) (node (node (lf 33537319477261) (lf 864791188308672536) (lf 33537319477261) (lf 33537319477261)) (node (lf 1459208065340948484) (lf 114358605307916) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16040943823) (lf 8707691939896383438856) (lf 16040943823) (lf 16040943823)) (node (lf 3490139) (lf 114361155616818) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074117765) (lf 286744) (lf 1062977063193772136) (lf 11074117765)) (node (lf 58827831894059) (lf 12080382004) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092566125265038) (lf 1062954526560845862) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298289549712696230074) (lf 909804098328018956) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9887797112474236461060) (lf 16107724912) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 33538661834773) (lf 9297996781644673400884) (lf 33538661834773) (lf 33538661834773)) (node (lf 106994141370981130044981282) (lf 127556167467068) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3383707) (lf 129750157590548) (lf 3383707) (lf 3383707))) (node (node (lf 10182836931263069331474) (lf 85771570872336) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 32439015923739) (lf 127558314950719) (lf 32439015923739) (lf 32439015923739)) (node (lf 8255266891) (lf 1062977068226936936) (lf 8255266891) (lf 8255266891)) (node (lf 3424567) (lf 828755793951522858) (lf 3424567) (lf 3424567))) (node (node (lf 516119) (lf 1080976068271767576) (lf 516119) (lf 516119)) (node (lf 1712327) (lf 105015306240020) (lf 1712327) (lf 1712327)) (node (lf 16175194345) (lf 1062963870396416008) (lf 16175194345) (lf 16175194345)) (node (lf 3211625) (lf 936857586492817464) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355835527) (lf 131954482479128) (lf 13355835527) (lf 13355835527)) (node (lf 129753781928076) (lf 12483231802) (lf 129753781928076) (lf 129753781928076)) (node (lf 65426781003847) (lf 1062972119015325738) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056887) (lf 91264028819476) (lf 1056887) (lf 1056887))) (node (node (lf 5301723143) (lf 107214061633582) (lf 5301723143) (lf 5301723143)) (node (lf 101167217918116) (lf 7527136375461634375738) (lf 101167217918116) (lf 101167217918116)) (node (lf 7315726437) (lf 13960208452) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 909817289648865316) (lf 3522833) (lf 3522833))) (node (node (lf 31337759301653) (lf 810727104206766096) (lf 31337759301653) (lf 31337759301653)) (node (lf 68723570860061) (lf 74773166522376) (lf 68723570860061) (lf 68723570860061)) (node (lf 68727060930661) (lf 936825697433911304) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440961) (lf 93466273546282) (lf 3440961) (lf 3440961))) (node (node (lf 2214830105) (lf 10469687324) (lf 2214830105) (lf 2214830105)) (node (lf 58829174300683) (lf 6376013844) (lf 58829174300683) (lf 58829174300683)) (node (lf 7718199347) (lf 6789140486433576091660) (lf 7718199347) (lf 7718199347)) (node (lf 3277173) (lf 129749620391996) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 108859436351556) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 7600923335263932383260) (lf 1400995) (lf 1400995)) (node (lf 59928551710789) (lf 1004411579561197604) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986667575) (lf 8707664920497642422284) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033271307) (lf 11677491246) (lf 5033271307) (lf 5033271307)) (node (lf 1974465) (lf 983126) (lf 1974465) (lf 1974465)) (node (lf 14698520733) (lf 105015708975160) (lf 14698520733) (lf 14698520733)) (node (lf 1958079) (lf 1044936275599491092) (lf 1958079) (lf 1958079))) (node (node (lf 9731956873) (lf 105564055994432) (lf 9731956873) (lf 9731956873)) (node (lf 135801968418983) (lf 981890279936835648) (lf 135801968418983) (lf 135801968418983)) (node (lf 7986798631) (lf 1044957722384859206) (lf 7986798631) (lf 7986798631)) (node (lf 3522847) (lf 114360216092708) (lf 3522847) (lf 3522847))) (node (node (lf 12550627475) (lf 786456) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705568800) (lf 122604941901836) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584211047) (lf 7453250292487068925960) (lf 7584211047) (lf 7584211047)) (node (lf 3457359) (lf 1062947375842558002) (lf 3457359) (lf 3457359)))) (node (node (node (lf 872488965) (lf 13087408144) (lf 114362497794118) (lf 872488965)) (node (lf 10847144912192639614982) (lf 113261375242286) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 61028197556295) (lf 860288695038050342) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255332411) (lf 76973599064076) (lf 8255332411) (lf 8255332411))) (node (node (lf 1155085) (lf 13825761358) (lf 1155085) (lf 1155085)) (node (lf 133603213598867) (lf 864786794020339758) (lf 133603213598867) (lf 133603213598867)) (node (lf 1585337444088922144) (lf 4563918908) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 141304157569216) (lf 7785185300) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 5570256915) (lf 131952334995552) (lf 5570256915) (lf 5570256915)) (node (lf 66524279119897) (lf 1135039055815114848) (lf 66524279119897) (lf 66524279119897)) (node (lf 1621357445551800420) (lf 129756331606111) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3309867) (lf 1062940778772856870) (lf 3309867) (lf 3309867))) (node (node (lf 10478020867438799962124) (lf 918836583665713176) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1630279) (lf 1044957718492545036) (lf 1630279) (lf 1630279)) (node (lf 16040714415) (lf 909801896486076424) (lf 16040714415) (lf 16040714415)) (node (lf 3440993) (lf 1062947376379822130) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1543577607) (lf 107214061027352) (lf 1543577607) (lf 1543577607)) (node (lf 15772016811) (lf 105565330604086) (lf 15772016811) (lf 15772016811)) (node (lf 14027448465) (lf 860285396771553322) (lf 14027448465) (lf 14027448465)) (node (lf 70926889558125) (lf 114358605479948) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13758505101) (lf 16912449571) (lf 13758505101) (lf 13758505101)) (node (lf 64324987412501) (lf 8855301945472603127860) (lf 64324987412501) (lf 64324987412501)) (node (lf 1876163) (lf 129749620613180) (lf 1876163) (lf 1876163)) (node (lf 3260681) (lf 936842191987621924) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 100065222246416) (lf 1237015) (lf 1237015)) (node (lf 138001260109979) (lf 74773166194696) (lf 138001260109979) (lf 138001260109979)) (node (lf 16846266603) (lf 127558315049064) (lf 16846266603) (lf 16846266603)) (node (lf 3359035) (lf 8560118005998136262698) (lf 3359035) (lf 3359035))) (node (node (lf 1319055) (lf 131948912230424) (lf 1319055) (lf 1319055)) (node (lf 1908945) (lf 12818284564) (lf 1908945) (lf 1908945)) (node (lf 16175177937) (lf 1062924286635638792) (lf 16175177937) (lf 16175177937)) (node (lf 3244397) (lf 114361557991480) (lf 3244397) (lf 3244397)))) (node (node (node (lf 7305658333200028598407) (lf 10469531676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049777679) (lf 12885606464) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104422856248573974) (lf 105015306321970) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007679) (lf 93462515236884) (lf 1007679) (lf 1007679))) (node (node (lf 13892722831) (lf 107214464090164) (lf 13892722831) (lf 13892722831)) (node (lf 12349513892) (lf 864793391090106426) (lf 12349513892) (lf 12349513892)) (node (lf 7852630117) (lf 6376013892) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 90167738597412) (lf 3293461) (lf 3293461))) (node (node (lf 10330320810210796666888) (lf 10469212184) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570810909) (lf 122604673859592) (lf 68723570810909) (lf 68723570810909)) (node (lf 13429734148749317144652) (lf 828737101985120264) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3547567) (lf 8707773023381373927466) (lf 3547567) (lf 3547567))) (node (node (lf 2214797329) (lf 10469965852) (lf 2214797329) (lf 2214797329)) (node (lf 99740291179273090748661770) (lf 129757338238996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727597867123) (lf 936838891842076684) (lf 68727597867123) (lf 68727597867123)) (node (lf 3375481) (lf 1062958370958917692) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335429) (lf 107212852977692) (lf 111058459639876) (lf 1335429)) (node (lf 1315106070263537698) (lf 9298023790048298139676) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1495254455082893380) (lf 114360215920676) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 66528440393833) (lf 7305739392490930634764) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5033385995) (lf 13087703092) (lf 5033385995) (lf 5033385995)) (node (lf 32439284441139) (lf 16107044960) (lf 32439284441139) (lf 32439284441139)) (node (lf 2072733) (lf 1004411580903374904) (lf 2072733) (lf 2072733)) (node (lf 8658067569) (lf 108856349261844) (lf 8658067569) (lf 8658067569))) (node (node (lf 10805715081) (lf 981896882039767116) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925142) (lf 9298239982621621616704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15638257863) (lf 122609506795594) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 6789167522324991524902) (lf 3260709) (lf 3260709))) (node (node (lf 14698373275) (lf 864786790262095896) (lf 14698373275) (lf 14698373275)) (node (lf 1597507) (lf 860280996711710732) (lf 1597507) (lf 1597507)) (node (lf 7449960495) (lf 801715505026449416) (lf 7449960495) (lf 7449960495)) (node (lf 3277139) (lf 114361155223602) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1409392645) (lf 918841536031588368) (lf 1044946171204354122) (lf 1409392645)) (node (lf 127005875298439) (lf 131953073193006) (lf 127005875298439) (lf 127005875298439)) (node (lf 12322920488879339913230) (lf 105014501081126) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980599019) (lf 76971317428236) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944059559941) (lf 14631329882) (lf 15944059559941) (lf 15944059559941)) (node (lf 8929061900174174208146) (lf 6863008549512073887796) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 876645) (lf 122608834625596) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 1062960569982205972) (lf 3219847) (lf 3219847))) (node (node (lf 97866870866067) (lf 131952335061104) (lf 97866870866067) (lf 97866870866067)) (node (lf 105565532897460) (lf 14965792788) (lf 105565532897460) (lf 105565532897460)) (node (lf 16175145189) (lf 14966980724) (lf 16175145189) (lf 16175145189)) (node (lf 3506479) (lf 1062963872409681958) (lf 3506479) (lf 3506479))) (node (node (lf 87971467575436) (lf 981890277923356696) (lf 87971467575436) (lf 87971467575436)) (node (lf 12027736550504854511682) (lf 76973599350796) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 70926084186217) (lf 1062924286098374664) (lf 70926084186217) (lf 70926084186217)) (node (lf 3539297) (lf 1062950674377441336) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2617434119) (lf 112161125400600) (lf 2617434119) (lf 2617434119)) (node (lf 1400997) (lf 12214796342) (lf 1400997) (lf 1400997)) (node (lf 63228026216531) (lf 122606955495466) (lf 63228026216531) (lf 63228026216531)) (node (lf 14020102025499227619436) (lf 1062926485658894348) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 7526974222789667537028) (lf 878300895061114926) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339638464533) (lf 918833286473154612) (lf 31339638464533) (lf 31339638464533)) (node (lf 1892547) (lf 7785406524) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 936846590034198564) (lf 3244301) (lf 3244301))) (node (node (lf 5838675991) (lf 113259361976336) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998078618) (lf 1004393985495842824) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040943787) (lf 630578715964833800) (lf 16040943787) (lf 16040943787)) (node (lf 3522875) (lf 114360618287146) (lf 3522875) (lf 3522875))) (node (node (lf 1269903) (lf 138546787385368) (lf 1269903) (lf 1269903)) (node (lf 127557309087880) (lf 6375899156) (lf 127557309087880) (lf 127557309087880)) (node (lf 9445818464107210014928) (lf 801717702841499660) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3285391) (lf 1062950674377621560) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9739988966106397196292) (lf 878301993364799516) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745452199) (lf 12885884992) (lf 11745452199) (lf 11745452199)) (node (lf 67626072694811) (lf 97862910771250) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105595) (lf 1062942977795899412) (lf 2105595) (lf 2105595))) (node (node (lf 13892706439) (lf 100066497658934) (lf 13892706439) (lf 13892706439)) (node (lf 30239992635415) (lf 1135009369001033786) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852564517) (lf 127558314950724) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 1044925280483311652) (lf 3490073) (lf 3490073))) (node (node (lf 1946378259) (lf 85768349646872) (lf 1946378259) (lf 1946378259)) (node (lf 532543) (lf 105012487929864) (lf 532543) (lf 532543)) (node (lf 16175177963) (lf 1062924286098046984) (lf 16175177963) (lf 16175177963)) (node (lf 3260741) (lf 114360618745898) (lf 3260741) (lf 3260741))) (node (node (lf 6509830161) (lf 7084360458003596869660) (lf 6509830161) (lf 6509830161)) (node (lf 129207314784459) (lf 14966226964) (lf 129207314784459) (lf 129207314784459)) (node (lf 112434676557187077582389300) (lf 936839991353720844) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3539321) (lf 111058459639868) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335431) (lf 112163272884259) (lf 13959594052) (lf 1335431)) (node (lf 12148056197) (lf 1134992876326617116) (lf 12148056197) (lf 12148056197)) (node (lf 114912724082829) (lf 1044940127917113380) (lf 114912724082829) (lf 114912724082829)) (node (lf 13872496543863466164280) (lf 8560117989505461846028) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11476770955) (lf 12885426211) (lf 11476770955) (lf 11476770955)) (node (lf 92487031319406406334308386) (lf 138554572243056) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 794719) (lf 122609506648120) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 129749620326420) (lf 8658034785) (lf 8658034785))) (node (node (lf 1204243) (lf 112163273244748) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 1080976068271849548) (lf 35737953558581) (lf 35737953558581)) (node (lf 16577781959) (lf 111063493148746) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 936849888703348774) (lf 3211559) (lf 3211559))) (node (node (lf 33537051025429) (lf 864790088797028376) (lf 33537051025429) (lf 33537051025429)) (node (lf 680003) (lf 122604942229516) (lf 680003) (lf 680003)) (node (lf 110620845065368920025317422) (lf 8707664918298619166728) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3490135) (lf 97864320057394) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630683653) (lf 1080953530431176720) (lf 129756331606098) (lf 4630683653)) (node (lf 1035927981061849222) (lf 102266661453876) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813078204559) (lf 122609506500646) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315707) (lf 936857583540027404) (lf 16846315707) (lf 16846315707))) (node (node (lf 81000833945388945089052676) (lf 1597536) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638579237) (lf 7084387492795500675124) (lf 31339638579237) (lf 31339638579237)) (node (lf 843843) (lf 13960208444) (lf 843843) (lf 843843)) (node (lf 3293443) (lf 13959594004) (lf 3293443) (lf 3293443))) (node (node (lf 29139004497941) (lf 864770297587499024) (lf 29139004497941) (lf 29139004497941)) (node (lf 12886417588) (lf 14965792828) (lf 12886417588) (lf 12886417588)) (node (lf 7315742795) (lf 129757338239058) (lf 7315742795) (lf 7315742795)) (node (lf 3277107) (lf 7453286339975785627690) (lf 3277107) (lf 3277107))) (node (node (lf 221207) (lf 1135012667535654936) (lf 221207) (lf 221207)) (node (lf 15503843527) (lf 105014500835348) (lf 15503843527) (lf 15503843527)) (node (lf 1657395039200723052) (lf 74772294172680) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3260771) (lf 101160573239352) (lf 3260771) (lf 3260771)))) (node (node (node (lf 10134560903) (lf 13086933016) (lf 10134560903) (lf 10134560903)) (node (lf 1351821) (lf 12482953274) (lf 1351821) (lf 1351821)) (node (lf 12470512453668972421186) (lf 909820589593149482) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980599021) (lf 90164517175316) (lf 16980599021) (lf 16980599021))) (node (node (lf 3154255887) (lf 927848737299611694) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299813) (lf 7084387493895012302902) (lf 64325524299813) (lf 64325524299813)) (node (lf 1925283) (lf 122608834625604) (lf 1925283) (lf 1925283)) (node (lf 3408145) (lf 936849888569131044) (lf 3408145) (lf 3408145))) (node (node (lf 5838921751) (lf 131951059927056) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026781) (lf 860288693024784392) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224444023324234301610) (lf 6789032397843495747592) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326269) (lf 909820588183814186) (lf 3326269) (lf 3326269))) (node (node (lf 1826967) (lf 100066027552796) (lf 1826967) (lf 1826967)) (node (lf 58829979623499) (lf 122609103093780) (lf 58829979623499) (lf 58829979623499)) (node (lf 7852679251) (lf 909804095509004300) (lf 7852679251) (lf 7852679251)) (node (lf 3506545) (lf 111055641018428) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1188963496839159812) (lf 927848736091652124) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 96218744414351) (lf 13690994764) (lf 96218744414351) (lf 96218744414351)) (node (lf 16846119115) (lf 114362028539954) (lf 16846119115) (lf 16846119115)) (node (lf 2105535) (lf 97861098684436) (lf 2105535) (lf 2105535))) (node (node (lf 9346855575561) (lf 107214866661434) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 918839883542921280) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15906676901) (lf 12818743364) (lf 15906676901) (lf 15906676901)) (node (lf 3473693) (lf 936857585150640164) (lf 3473693) (lf 3473693))) (node (node (lf 6107127827) (lf 12080021528) (lf 6107127827) (lf 6107127827)) (node (lf 1581247) (lf 1044957718224109576) (lf 1581247) (lf 1581247)) (node (lf 16980517101) (lf 738665110243147784) (lf 16980517101) (lf 16980517101)) (node (lf 3211591) (lf 936849889508655154) (lf 3211591) (lf 3211591))) (node (node (lf 12953329809) (lf 9297969746852769595420) (lf 12953329809) (lf 12953329809)) (node (lf 120410416439435) (lf 1004396186398179364) (lf 120410416439435) (lf 120410416439435)) (node (lf 13724936103172250566708) (lf 936842190377009164) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3391869) (lf 13959594044) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p26575 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x83411d4241841a0902158c21105610ad610882b48473083411c431387060c4a18bc383062d0ae610882b88567084415942b784220ada12ac20f04a90f161d083c4880f0e8c203440987461022242c4a70909413e1d1904ea24b0e848924575841a15d28a3c125054243a40a5514582e2450e3d786f58fe61bd2383c7070391450601f83aaa27f00fc093913d829644ee3de83aaa273049c88a51378e961e7e3da879e8e8f1fcc3a35135849a0d4a899c18b036d44c611c823b00221324111512f8bf644b61d5912b8ef21fa2894c1252229449e37787e8a24b01b429183c48c6b084431d8635057103c607a80f100550eae1cc83aa895f127c35384aea24705e40d640eb832a03ac0f1512183da1edc0d687038ede1c0a88fc1f9221d168e31d83548967127c25945a18b461684271511d8f5e1fc63f987f0864f44744c28327130144761988329149d446e28c8538a233103c20a8e46a22f1cec3b85115873200fc0a487bd0755441e8838992a227062406481b6a2231aa42bf8662a21f127c35384af21760e32886c3a30aba138a1abc38106ad442e0228061010944262a0808d098e09243e187318ec21cc2883ca77064a295a882c01d0109440e290851d0d21440612683548543082415050ff8c760d5a1cac6ab07291f2e3e586d18f521b42836c20d0a3208ea399d06d0e6543f606f82748bcb143c2f282f9098e08bc36187c286b30e041ac50fb870218ec1ac50f98d2a17cc32c50f789d614c2305c60b131d2b462d685a909c52aee103808d0495267627583aa863f0c7c4ce89a515720cc455d49a5864a0ca4568499d863e26944ce8327133d43d634b8658a1e700ec1d6507b840e026412543ad89e20eb2359c41509e215041cc8207011a00ec35947798f521de24d3c127007a0b8c842907b02911bbe3d486ee8f2f17442e386908437080c3cb87d70e2e086a3dec77b0de31d84378472d89a6135432346e38a46269a305c28312fa0a3449e828f13220dfc4258847093e1a8c0fb84b102b307dc351849f0b260df406f83410f561ec440487dd0e0a1ccc40386e30fb643c413a8107021216fc2e082430a160144046802f0a82139c125872f0e5a1ea43f686bf0f7a1c8400784c7045e056430581c90cea05d43128358a1e3164c1be80df04e543be24f86a3096143b612f8e24a14b13bc85250eba0ce1c42874c73b0dd1439e1d084a90789439604c82488e771fe439d50e3a1c613dc279902aa1c73be42778efaa1c3438480e84f52085438627784f1203d0bf61bd82fc875300d41d4807921bf1b2c3b950b986ee42e286ec03507513d0610382091e8142fe1d084a9217e30fa86dc301134d43660508404a1af06340c48404a1ab1d8c869c8090e6543460e881e10239433e24f84b1035643363d690cb90021bf2861c6370c6a138a11ec20d047940d60508406934f08344d34e439c86407486190109c87390c208840f1c99390e81a84151c8543262ac84070806009431e84e2a18f0dfc1ca50c582f611f2861c413081e38d2222c4a901f21112860c0a1081142fe03683c49b7b36f46e384151acd42f624f81f9217212c485dc76b0f671ed43d950b983f20e3a85bc63303060d2a85ac3810c86168434850a3898e428c2b950b3859e04940a550b189da086a857c51100b60ef226cc0a709b2135c2698255031e00aa856c2bf215701ec38986cb8ff61b2a854c7710755429e3e78714874b0e641d250a58caa15ca851c7cd0ff21ee210bc203042d428610180390439427e29f856ea13b080c84dc2df043942661cc83aca12f15042b750958caa15c2849c3a9212315cc847c7750f9f1fb43e7508d85be422e32a85fc8e53422c39446bd8d7a1f9c2fe46b384961ca435987710759422e3fc8770843300ec10384f90431422627a803f0759421e093814aa10b13dc171821ca10707b4840c1c9095e1c1440487aaa0ff0e7c2ef812708c941f60a5907b8e2e1bb63eb86eca0f3055c30381730c421bdc3da87f4a0ef0dec0aa860905fe18843a288090fdd41d61d190748aeb14641838069047d15c62ba84b70ae141d62ae80ab080d418612f9060a0e7190c1aa44458b5e1112838c4a90b5e1122393c4a908891b0e3618726a0df1c943c1c7a90f0541b640487d88f0f1fe43c3477d8d661df2835c77d0ff21f12834c5410a7e3b32833c7f90e51419635e8796a0c714241dd47c78a621ade35b87c68e7f1af439f477f8d6e1dfa830c2611c75417e34b85c08e3f1fec38f505d8e3e1fec395505b8d3a187238ec7f90e39416639e90578fda1cb282ac50b0a61414e08590518f622b8e3ee86e2937b058c0b0802a9357037c08449a780da08fa363c74f10121ff21c6c37707191b162c986a30942037c0fb84b10f561ec436386c50f461b8c3ed847d020e104c2df431f863e26ac1978323134d26ae18f8ae3064226f218fc32d063e0cac4d5504f831206342044fcda09e3f3420a8fbaa09f104c2088fc29da30e8c7688ff5209b10547ef4ed1882610447f342bf8406086215ec2bd209a413c77782bf1f210af676882d5057a0b4476c504f85860b64769504da0963b4682682c905be3b42826cee3058a3e0a825cedb1ef60b347dc4d5986560cb443443a787320e9a6abcd591aae00bc0198dd09aaf35646b680391aad35660188037007a3562824c1f90715) (q (ReplayFast.packedGroup 6 0x14428590c8a4171adc387520982fa0d2a903c03b2132481606092038db61dea900c24b00a247fe35f872ea3fb14c48fdc6b70ee547361c091cca3f3433c04251f7a2a212ca8fac767071d47ce3ce87aea2cb459421a51f18782111a8f7c7a50f5947b61c681af23d71c043b551e981c2041a8f3d1ad075547962b486e6a3c71e6c3d584b2a3c3093487d51df82a60544150873f0d7546ee0bc91baa3bb061c0c4802aa3770d9c8dd51db95c61c128ecc22506311e363d2878ca3af1f642df46c5830618cc36251d58ae61f4e36d87d2a3a71a6c1b09196a3a30f6c8e7c59d0869473631f83570bd317a434851cb8b3a09ca8e4c03b0189471e358871104391b9e06f85930dcd463e1b6918ea2cb459408351c595c6470a2cdc3670b35470e06f8106a3831a2414051bf86da46828dec24321e146ee315834ca3731a6c1c691b78cb646d63eb8764a3671e443df5169a2d216fa2e1c44b0b85450e259914302e5454e3519153229920163528804a36307048cb51af843a46b638d877aa35718cc1ed847ca353093c2af51a7871645ac0b951a5937a0c628d1c0e9086d46860f5910ea33f1914242519d8afa138a8cdc60f0c1b057c237459b8c5605e41bc869903da127c3d587ad0e9e432c3eb834d069606b40d7865b0cb2423404685410bc2049405d856f0f9a419c39d870d04920a84306859b0f7145e62c89178a333037c8cbc38d2306041a402d18722e616fa383d0cb0e0d1c0e32d87031009457e0d7915f020d46560c1847ca327018411e51918a3208f28c7c69b071946360eb811ca31718a423e517da292429c2b9466983da45f22e1c3f3088916f62e186690b7946260f684b2a30f07ac8c2c6a50719460e372876aa3031a9c1c6517f808a088a8bed14d219a06ba8bdc6b10dd205228bcc0e1086945de8b68108a2eb06bc86684b2a2e71db43f051718d621dc28b7c04521e545b657187b1096545ae37b876aa2d312cc8b3c7b30fbd45963c586dca2c7167413a51618de21c2a8afcae30dfd45768328776a2b718a423d515988223bd28abc14b001203128aac4b322a7196c8a8c7d70f5944d68a69051021144261c5876b220f1ecc25951018ef21c2287ec7310e1543ce27e8222a1cb1ee43d550dd8d821eaa867c05d00be078a864c6bf0e11431627d8538a0a7414c8a650bd83921efa373c1070b7e1b9c3f050b380360212858c4f5225d42b62d285d6a15318a43f9509d81c20422849c69909651d5e3ab87b6a11b1964277865a82b30e040ac508589ea42a2841c207221141de24f9082a0c70e6484945e5840a1792824c1ed219d0ea61cc83a8934f00cc856499d89ee4232409c377217920461949076901f0e0489a40eb894e03aa406c41521e5202e01a899c90130df487e4807870a4402400c327220d1ffe10189a6875b0e641d647fb873243723fcc54b21c91fce25090c48fdb0e6c83147e7807a42123eec4f721391ed610190b08f530e8c86447a7807e42ca14ec209053908561018214871f0ddc1c7427386fa09ca125c207049509261038248876f0e6c1db43bd87360ef217fc37b05fd08be102822e845b08141164231840a08c213ac37d04e909c61be827087df0e741f742fb86f60bea10ec20304390a8e10482a2853f082414f476f86ee41221c5c37707150e261bb838888c70e7c23143b987360ee21ddc39b0775117e1cf845e88c30e7c230447d894211f221ac4a5086911e625084788dfb1dbc37e476d8ede1db23abc76f0ead1d363b7874c8e731dbc39c46e78ede1b9a0e4c7b503911c063da87008f231ed43c847618f6a1e9a372c7b50dc91bde3da86f6801f1d84007475f8ec21d7a38dc7610e351b6e3b086da8da71d8436947438ec21d0a35fc7a90d7d1b663d486d88fb71f743ed478f8fba1e3a39ac7dd0e691e763f9879c8faf20043ff47a590021e923c4c8010f111d4640087508f7320243dc46c190121b023d1c8090f451e6e404879a8f1720243c5474f90121d3a3a2c8090e891f563eb87e6830b1fb40c2475b8fda1d6a36bc7ed0dad167e3fd859e8e1b1fe438646b18ff21ac23cac7f90f2919d640786748f87204c33a47c1901619d23dfc8110ce91eee40686748f73201c33a459f8faa167a263c7bf098d1c3e3dd84c68e1b1ee4263470b8f86131a384c7c1098d072638681c88e0b1c2c0e446fd8e1e072237cc70903911b0638281c8830b1be40c2400f8d82003a35fc6bf001d1aee35d800e8d731ae400746b58d6a003a358c6b1001d12c60f6849f09621eb440086fd02f206b43ff862b0cb21eac404874f059e0d2a84dc20309de426a1a5c37906950d361bc834c88f7128423d446d894611b2237c4a308dd10de252843687db0e741f643f1873a0fc21f5c39d07d511961cf84648957127c25544ad893e12b28a7c1f9095d168e1c085a2872b0dfc1ca510d841e443287fc38121fd436e29190daa29b07dc877514b8d4e42e283dc54b20f5435e1d190d6a1b30e8c86c50c187464302844c3992111452627990a0a16f0de485b5035874640d2857c39b215d41ce1c0907285030e1414042238416088a224c4a90891102e1d1840a880b0e8c20244038746100a221c4a9088511062548440888f12a4223431587060c5218cc38306310c6e1c1831a86b70e041ad435587020d521a9c38106a508fe106823e8477) (ReplayFast.packedGroup 6 0x1dec36d82390476012c00d84d30a06095495e825f25ae16cc14980fd25b24aac5a592d125a54b6627590990ef61b6c5cb8c55018e06a45e152d7870a1ffc1c1823b0a0613ac61b840d254f42649538772a5a71ffc12f8261256230dc20690990ee2419c9698b8d17da2f3c9478bc6a5a7081c3ff8385070608e402592b1186e103484c877b0db60e649698125001e02345cd92d587060dfc19e52d3973231bc0d49290a5a31dcc35b877b0da60e0c1bf92c700fa43dc1988a4e9a1b0d0c62c4c378ffe30dc6864b53808200d45a952cd811a023c62c92a319c544c601a83ab21be01ea686c7ff1a1a0e141c192b1041a4b3489852cf8f061c22966c38306fe0cf417552cb8ee20eaa964c6bd0f014b1e01a877b0ee61b4c35b807d065243da394c72921314b169628cf309ea352a962c4eb09d233fa686cd0d25674acc27684eb18114ace67984f9183d34363ff92b5257a4acc93f8d0c9a331d1c37c4d0d988234346798b7d00a601041c18385047208ec958801b09a6140c6428381070a0954631821d198e1c441a190670efa41ec1dd8d19085a101a960c4d30b114ace3ff92bd256a4b1496092b525664af2960c7ff258e4b0410e52c78e261adc3ff8c4119b61424298838306fe186c19e8c90a58b1ffc95e92b5256633fa961d27f0ffd4b0601992a88e6749ec3998808a57f16cc29752bd87060dfc400833d18054aee029807ca5730c7c19c8c90a56b0aec12092b5181231d41628cb0a56b0aec12092a518024ad461252b7a4fe2d9295ac2cf177515962b2870ca567010440852b187020e0c1c28239003a0ae426a823aa55f014c0b6807c96bb31041c1838518ea31e46008c87047201040308b5d255b459415f424187020e0c1c282b30562135400e8240813f027c12a52ab811a0302954d27f16d54a9e35b852ea54b01048f382bea2cb00d438c87790ff61054207850900a61c4438c87130efa1b4435b87ed00fa01ec29781ef01c216d48b252a387020e1494fc55d01560952905d20b0a614a5e2a0870ca51330dc3ff51078dde052a3a5d249220e1d2a936c1270bbe118a8d7d0650f01312e25280e90391311e3bf86b4988b1afc38c4c4187060e14291806d048130de1c1838520d92efe2a890c08fff1ffc5df4c338036035a5fcd1af2131269621c90749023479c10e43b78a120eda3ffc811186e1c5c3ea89a505764a5c5fc803d0e321bbc0a5928918961ffc4d282bb253e17f41b68c32986f4a5c5fc89a5057649b23ffcc330ffe312a5cac42301ad1ffe94b8bf90ffe311427689a505762efc01e821d0e2e1f5438c86ef253e310484381a9133a2e541318c468fff4a5c5fc87ff09f230da3ffc7ff189520460938c408fff4a5c5fc89a505762efc01e821d0e2e1f5438c86ef0a4e0e041c1837f253e30cc62090870ffe17f42fd865106ce204456f52a18aa2162294fc5df18814a763e7856ca53708544ffc9ff01814a6600080030496416415147c38fb2170239cc7390f854a5e12f8bbf172a07440ec8261186606dc0d492971866311c343867f06fe312c3318655142d4a5e6198687070219fc4f083610cc627c294ac655068629a2949c35f158d4a4604680c4a51f0d0c945c541157527fe36b871493ef27dc4fa836113fd4a1e284928380a60ef2940c03d250d30be28490f69857179c0988462934b0e0c4d28c2f18564a0451e4c2f986e4a244d2838306fe312c5df9283007e4a2c55c85e105421d0439d86ef0fc605242fd8331066a30ba946c38107060acc15884cd002a088a945d281059e30aa944cc4b09ea30da943c1490dda1c5c10e52858bc217ea941c3810706047c09282b118551fae3f5871b043926961c1837f066a269289bd13708dd2696941837f185e26944bf5283a50230ac62582cf177d4a061c0838305660ac42668015177e088c62582e317f149fe1c1838524fb018411c527b8b2616fa93cc3790c561ee2911c1cf03ae488a93bc7450ec5465e35281f5232d49d602083a524e746b415f45e98bd617a2938c62b0cb549be7468fd505c63b7a936c03d0429473e07491cea4d7419426351518c521a640f6909306de4542912c1f701c24894259526980a200d403e90df074d499e0ab92658d3e498e0f9926182e21bd43d784b2a43f1a6490f525fa3060e3a92ec1790c560d2a92dc613063549660fb91e8a4af07dc25952558c1e057c17f525382ae181c2365251852a0bb2381c3670e05493e3a687b6a49b26f401582a7062d492e0f6817b22e9492619481550c120bfa923c62922a949160f98172a487181c30e4187830e06da920c69f228707cc8a1523f83e20dac34d832b071548f61c0818b03c547c607b85a523e148ee0c58358a47316bc07c8446a437057c90d51fda3fa426286ad0d504e546060fc9180a32b18cc8ca523783d21a5c05d91e4a3af1ee48eb5235817607a48499233a0a2041a8f0c18b23c148c60af860f03921d2c17e522fa3b6041a8bbc1f722ed420624f8157210148b6028822ea45704fc0f381aca45307b48495211a42206b2913c591244b10d43c7c78f0f61488e06a81b6a4431f7c2df521f896645468a88658a43b038406f8ab4a2ab1a648aa521b8c1e0bf290cd20f02e5485e37e8792a42b0adc18b52138322078a908c7010ea91c0e0bc862b0e0606ba907c6f50df11c1e38381aca41b))) (q (q (ReplayFast.packedGroup 6 0x2b4c60282c707324a8c120809f1822308c29d8c25081e13c42f08aa895a72ff455ec343147d2aa60ad82050d0e19fc1c183850caa198c55490a304522af255cc2a30e861c2a55bc6a10c3a1fdc4f9c76d071d1b0e350838e84330e041c1837f156e2ae41af89f2842f037c0fa91d284271b0c3bd416b82d6084c612816b04262e44569816b0426306c10b8b9104320aec6048bbb15be1ffc6024adf807e44b2563c6b10dd108661c083830562047c6128c1b18122eec6028ac704322b4e1318c22958f1a1c33f82630cc5084e109928c843300fc1c0837f05c219543ff8ac715a61fa41af91068427084c56f821704322d2c12f8b8c969719fc2b086870cc60aec5a5825f024e177c0e881d9173a06dc3ff87e30fd21e543bc8465211211c4206849a9697097c5d44b3582da445256fc26104be2ec219bc71d0459085e0b5821709ea302410cc25f1741085e0b58c250427097c5da416b82d613e427b8cfe82d7085c0b58213176a085c10c816b04262e345d48127166a01041c0838306fe0b8c2ef821d16961c6438b86ef0faa05240a585fb0bfa079c56f4213866e0104109838306fe4b545a982e3043a1c64377877921122dac0cd908719420bbc18f4b6b881a084c1c0838316ba0bbc1584b5380822d4c4084b5d802a008c06b4b5385ae32aa2a9d099211e15ba19bc553179201041c1837f066e0aec408455397ca01045e782d1043a1c5c3ea8bf30bbe26742a9416b82d62d4c5c6416b82b62d7407e821700820b5c10e87190e2e1bbc36887d500ee2dac0b5815b008203f416b821d0e321b4403b8113170d05ae1c0838306fe044c5bb81270bbe421c0a485fb0bfa05ac56fc32906622df41b38ade96fb0a541c0838306fe0ca41988adf02f206bc37d874f069649742ee85fc96d7010416b821d0e2e1f541c1837f17522ed42ef83270bf52d7610b804104322d7459a8ba9171a2d2c5da4b5d80822d4c5ae8b6b022a348a5b5c2e3043a1c443ca81271696177c251846296bb04546994b4b85c62d2a5a9c11517c12d2e10e85df024e0e7c0ad820506ea1c4438c87170f2a1bbc3ea846308ca421c0a485fb0bfa181c0ab862902f6079c34a862120f21fd4028876103921ac4049847c80ef01440b680768fff177c845409f87020e1404f441d8c3617ea10cc21704322e345f98be500820e640ad850b040a0e041c183850bbe107415d82b10566008c26d82551786421438685410aa7098c5f6441d8082107210cc2170082086420ed1e70f69086610b804102b6142c1c08383070a0aec17182b10566047c01185d909b609545da8c691a820afc1cc815b040a1c4438c87950e1a1de423285410a9642642388d511a3e10345df4217842e33fc1718bd4842f085c5d0821904c633e2120c381070a154c04f42198e2e1f5467f8ced0bbe2674658415b8ffe2d2c5be84ed255200cc0ad821904820aec3da87190ef22d4c95b8ba08433056c63f8b6b16962df42768213186e1ffc5cc842916b9056e9548c7f16d62d2c5be84ed186e1ffc620815b18fa4a8c20e8c1f18f2321c63a8c4f22ca086260fcc7f186e056c63e841d25462d2c954803300e22df427682030ffe310412082bb0f6a1c4438c877d0ef22d4c66d8c1f259a33e46768c59073614241de86bf0a8233ca63ecb4b255200cc5b58b7d09da30dc20687ff19c631f43fd82410ef60aec38d87b482b72d2c954803316d62df427687ff1882023c0ad8d2d18f2321c9568c749a5b0e745a592a9006601c45be84ed04061ffc620824105761ed438887190efa1de45a98cdb183e33e46768509077a1ac429f8cf388b61c320adc08f073a2d2c954803300e22df4276821304061ffc62083750ac24ad43da87110e321c4c3be86d10ef21adc5a98cdb1682307c28483bd07764aec358807b0a5e14c4676815b0b2210c40f7812f0d3a07249104c7fa4e62dac5a58b7d09da30dc20687ff1a5a31fc12082bb042e1c643bc8cf32132339a939c5610d1e19fc94485d7186e1ffc93f92732589429e853856ea4e70e141bf8bac96d749cc5b58b4b16fa13b410187ff18820dd49548071057e1c4438c87130efa1b443bc86b716a62d0466d8ba1183e0e6c28492bb259a0ef403d853103de055c35880ff025a04c437e87a124a54aa65b592c316d62d2c5be84ed186e103438c877921324aa43ff5273a4e64ade61b842719cd49ce5b58b4b16fa13b495b927316a54ade5b58b4b16fa13b43ff92d7043a0b1495b52d796962df42768c37081a4b4e38c877921314b0e5a58b7d09da084c3ff92b504392dae5b587fe99e72d2c01c8041186e2e842148ce696d749fc5a5803300822daa5bec7ff24fe2df25d6c0cf05252df65be92891696084c9594b7da5122d2c5be8033057e4a2438c877919e62d4e5a58033186e103484c4b4b8ffe49fc5d68b5316954a661a1929896a7097c9618bad16a630225a5cb4b006a00bc5d04b4b96d600ec5a552d18a1214ba60fcb6b00a6336a5d6cbad183e3022962c68f0cfe0e141bf90d10bae0a4a95ed28f0e5f1cbc36c9290983f4a2461b868f0cfe097c1308c1f08a2175a60fc7ff24fe30dc1c2837f0526114c8684bada51230dc20687ff24fe4af460f8b7d258a1fec12b92b104c2097c3b88c63190a351c6638bad20ce4a3a95ec7ff24fe30dc206838107060e141bf84eb2132) (ReplayFast.packedGroup 6 0xfb42549125178208141ce8d05166e12745e9854717de14fc19c870920c631f431686530b6a039a2a3c4a703a6076c05781b70a8e126a073c7730d6e1dc438e85310c061efc3c8843701ce03a41164547884a2f8a1f6c2f309522f6c8928bc11a0a2cdc24e83cd16a22f642088bf709d20144017808f21321dc43b9871d0f0e1adc117822d07e20fb4298852f0c1203a42c985470c3246cc21b4d058952142c2848bc1224a2f6a61ec4a90a16142461e91251a0934ee37981729a53485c21a4b2188b20ecc35849c3894e2c8493389c29a3703848bb4d0f8952142c2848cf79872449466f4c4d895231348928d14994f12a4898852f01fa16cc22a4c8fa2ce16fa610c1010df92fae27690a0975f1dec36d80c496ff10846474b47a522480c1d64a19894e12a420f90d8939b1fc43dd494388464362443c05b0a220eea2a1c5df13aa421a179ccf705e610344e68d1b08222ebc6538d491a9e13d4253854316fe00d45f589431a76177c09388870bfa192424d819b2279221e67b854316fe353c01a84f522590bce1798cf68fe7419435d42f39a1e353c27a90990eee1f5469d85df17d60bcc61085fa886707cc25987af0f561bd43d186c102e611f404980ff017d0bce1798d4f1a76177c27a90990ee21e545f5812708c6055c6a8877b0db60e645a3860708660b6c2f9813f0fe6346c23a88871432347e0f98c658d3e2876259911d0c41286659284971431221e24e84a90926125450f8a1d110e07cc34f84b301ca43723f9c55d1a3e108c6329291175d10ce17985df09ea42643b88795024e118c30381570eee1f543bd86f10f0e2d1c24e90870bfa079c3148695086618840b68b7f0a870f44694443382f61fd43f7876103921ee43f980930866150c1f74d519aa234ea83ec79d0df135466a784f521321dc43ca85df08ca049c5f54d4182ae07cc34c92609a5b0cbc9334d238d3e41da031c06321cd343e01f8bea99ab014435846bd8d7a1dda4a1c2e312853326208909898430b84664429d853a1dea4d1c0af04cd157625384a908cf02ac2ae840a85e730843248d23081a33545f58cf71a76353c093803f0bbe42243b8877b0f2a1bc423281490c520aec1798d1b0fe6108421187a31a922ebc3d5864f034612cc4d142f39a46103466a8d3b1a9e177c5f5812719ee42243b8879508ca05ec61086290f0e0bcc5a3849d1a52109c2128baf1a92068c3278339085e0f1c687442f88d2119c218842f217933565f58cf71a76353c01f9089024e3352691c4a71842192424d819b17d633dc69d8d4f007e13d4093913b0289329e4e6840f1a35039607280e70d6130865f58d4f19920b846a78cf71a7600fc27a81270bbe05244ead1270bf9268e4eb89a30be627524a1c26518410bce4a18ca719ee2fac01f8d3b1a9e177c09382db05e6118a68fc4a7095243642018405191e2ebc29d84d3003635248738d0f073613c44e69091101933ce07491ca99b707b44dac9b5096533563de8144995716042eb4ca18d4e42e4074859d21a9273e09385df2191273625384a921b2323c5d784151a912726351914d136b459c2e04943939a0c744a189cf051e26d4409c6a71025250e4e686a3095227242c8831d0b821f7c3f087b30eda452c4da828d229a250a3e4c7d50f912efe2f0812507561dc43bd87770e761bc45df44ff89fe45fa648c28d067d323e25384a919171544201465d8d321972643c0bb03d21a5c1b691b123d93206322819706b131fe1b68367135931f629f855389e2154a63cc61d18df44742594c4f889a111a620d0e9054530de0e5918c983f016c1164c1b84ee08f2600c2a320b24a2a5fed07d22912fce34485d697db46bc22f4be585c206a48434be185ba06a45eed07d04392f3e2a88406979315742044bc7811e104c0604339811e14fc19c4bc38a12014c1dd4b8d85c21ffc0d487e90dde421a5a9c301047d2d2631d8662957f142c9164aa38a1214c2257c71f0d690ce620983ee85ef0c0415a42f38f320a7637881488483105484c42298d0219e433142278036101a10cc0390066358a071c25103260d4a04fc09f02d60a7427c804105da2d4c5c680e31916087438c87170dde1f546378bc70432320484385df175108661c08a3e81c713e4020839902b60e041ba838506fe09045f98cd51692049410e87110e321c6c377814b033606940cf821905ee08a455f8aa3044e038c37e8ac50f6e12ba114c19b04320d0c1148c6884830e041798bcf04822af45e142f38bc213e4020815b07060dfc0928bc9043a1c4439d82a105e60ce46474bc9824a178427c8041179208725c6cb5309f201045cc8b8d173a2ed4092821d0bc22f2638887190e2e1cec3778bbf8faa2eee15187a717530d9c2fe4b9189f2010410e4aa9955218725a9cb53178e0b8c645429d813e05ac5d08c7502b62f5414e82f319220e0c1bf82ed06690a7609282cb007a098c67c825909e632c462c821d06861c4439d829c96fb13dc2f0821d05421cec3884b77881e2ec25b5c1eb23d92d4e16682cb17e5089e27c80410732081411391c69697312c3df4adf881e14fc2b9422982b608141c0838506fe0a641af8aa50452089c38586b10a76021c12a4ad380120a8a120c4f900824a8c1208bdd17da087420792d295531db43fb409f82d630045c882ed177630141638c090702)) (q (ReplayFast.packedGroup 6 0x44223e5c7cb00f543ae0bc90769fb717cc7ed40c78c664392061c0c70002030a86fc03500f640d686f87fa9de7108c81a49cd939a18822dcc7b10fb616e2713ce27081e38926f6cded1de6104c6f54ded882a103c6f650e9882238b2563cac7029540f6815903d0822395a873c1fb036d437601f85e1216143562f08125054542fe0928b56a1731fbc30e50a1899a13241808b53003a0ae25d4c39f17512ff601c8bfca123128c918508183e64202831c4f120c51076274841c999300fc664508b85c21ffa5bec2cd16f92e362778b8ca10b13c48b247338b261cca83ec1f5233112c61b284b0987b07dc61e505380720afa798c03b19913546275914097cb00dc5f24adf89e22b7a625c37d1895353e07491d09a93060c8d54d1183ea470a627c5a5189d086602082189a1f0d9c92e491183d6463a406c3991019202e1cc880a8ff3081c3fc47e784061f9a3b7c6a70edd241e22691f0911314242858f3090f3244443c890706be222243cc36106da21e2488c8fb12220d9c43e4d0b89d61fea5fcc4f917f134160468541049133de1fa80f30885329e28985150d21306e28c8c1a9907182417e478f849a320221bc4b30f1e10da63ec5550815019e03381e298f7142c1164c4d8bd20ada42fc1f102e1217642e885f09c531260f581f503e224ea621c35d06be27f24fdc35d06be27ea61fc5a709c530f606f9233229930ee0708591086d2fe60208bf89873129c9094c3583fa431a618c17b17c130b60f681ac97c307b40d74bdd8d3e490a5b8c39b0efa1c341ee8bc296af17841504b3b8d3e07cc8f19252966f049c0928c82902300f45ee464d8f361fba17dc04305f5151e2fe852d83361306324849a897f080c3f390eb0ff111de01892ae88bb1174273852d0a8e0984219445d8952117489283c7187d1176326847716ae149c2a38433181e11746268c311022130459b84bf22292cde61d847716ae149c2a38433181e05b45ef8b3585ca0c0419d44bf85c212fa408c39910161dc43ca873b059e2cd488a8165166d10ce25484328a5b12a429645478a4e151c02c464d895233da2a3c47716ae00cc2768547043a1c643bc88110c992cde2f382a108c649543079136902312a4892847716ae30c41cf880b19bd193623b8b57006613b410e87190ef20eac61c454785ba12fa299c0330a8d12fe2548c3488ef0f341e88d0688eb00f45f0445d824e30c217dc0610277044c042407f8a4e140c285850900fe2d5c03180590a16142403f8b5705f60aec2818c3b08ea11748bf84cd189a0b6c1678bdf0276130223ac2cb05ae13046218bde827730ec18082b5003a2d4a03fc52700b214242858d0f006a2cec28384b5097a12741d587710ef61e5437886d3186204ec0938463028a11940bd807e8277142c28482fb1862343c01a84b507561dc43ca84bd027611940b485090a16343c62682fb05c204ec25f8b3b02ca127428384bd006a12d41d587710f2a30c4231846f0f421bf43ce87730d6e141423a8477187a1eec5bf8619166e16dc29944c1895230b225fc035096a0eac3b884bf098201343588091012630f42ae8c5680ff01fc03e81e9009e013483e846e85f7343c284850b189a312401f881108ba14242858b710a0e141425a84bd0a0644bc30c82fb18760f1c85f42fb807e0eac3bb87d50bfa44bc18e8b3b093a12a4892864d0f761d1c5a18c7b05f60b941808a3c968700fc1d587710e76049415092492229193625491250c9a32da59dc4a91686449459d4811896a2042624c52700b1310e0308b52986b32dc8928c34985b31ec8928c2c986312a462191251a152dc6285850917be12d425e8d0516e2313430d912f1a1d2dc601f8d0e96af12a45b8912516ad2f7e2548c97224a30c250cc5fd008244b222ec4a908b910a621484a90b9e31f202cc059171e28641318bee943301645c78a19181e2ef41018bdf17ee31241798d0509da0e74384877917b20104207909897bf14fc2a08bc597be15745e24a1997be28645f14c7d822a1152624c5df17d1303e12f8059171d2fee0fb905297b7081c2739296978305c48b5838a975304c42f38ab880b301645bf80590aba0bcc5f784e71a0a2f14103854117d22fdc5ec839f17512ebe8fd90f69753177c880880c8ca7179c09886528bf7177c2fd4b378952142c284852c964301444d349c382620a8a48cc363175121565d790988ca70d0c60045f58a160144116454789da0afa296cd11224a312222ec50b0a1210ce5fd9125181d039e85d914e80b32f7c0738be317b210cc2128be900760bcc275841121321dc43c3808f17de14fc1f884751a0a1dec36d8339073a2cdc06080591642080c1038bbd04ae2f1202cc03b05e613ac20890990ee21e1c19c84310ef61b6c3be808f093a0ef40298059018a07a48ed810888672f6401d82f309d6104484c87730d6e1ddc3ea877b0db6023c68284a709522fdc5f485df086614b42fa85b30c92115424d80fd033602fa219cbd9007613ac20890990ef61b6c3b8877d011e0e746828b37093a186c30c83d116a2014c5e183bd086211a44e18b2108ea11cc48c885520ee10ca073c0e717b10fb6358845d0e19039e1798bdb17be104401d84eb095244945e08d0521321dcc35b80e709260f345a88051194e2f8a073cbdf082200ec17984eb21321dc43c3877917b6) (ReplayFast.packedGroup 6 0xca48ed47b58b3a468a291c0330f6901b6291806c87db0e7c1f6442f894a10ba694c4a51a512dc62848b709573082455c4c798d2a31e28efc15523bd27ce341867b13e6198a99ece4326394cee7e98e1b082a3ef299cd08f074927ce997829113e646ba989c9e514ba0d7c53549f3863a1584146858b13e50e260b9916b07113b9e03093129bd33b9c6f4533783260d6299ac03f00823982118c05b046144b627a803f225a17fa999c9eb2663204c4f14a6182f605e45304c8f8d46323c8e8532f84c20bba28ec51d04754cb60d492bca2e728ac8e78a6ca2d345cc96e49f3a2d229cc54b898f22ce1a940f889f30fc145a6409898522d229d2995c2a50b454ca63d785ed94aa17b454653278a7e15047a5451389fa144a992c41523a94c8e535881314fd30de61b90e6a30b46148b9d17322cd3b9e77284111dcd07fe0ff8394a3cf2e4427c804123cd4c6698c833ca643049c98fc4f522293c4e27a8f12a63b261c541833114d54c6e177931986020bb298bc4f109d63c4298ac4ed09e613e481353138a3a08f2988cf0d081e3c0a987c51d04fa08f2986c5df0bc2366a985c5df0bf94c1e1af9306936b1a8c4da50ab806642ac10e4f3380a601447995309807e42c294dc08d253535ce01e8d72a3ab150404691d5018147ae27890e29753081c1a18ba895f72bec8f54be183da2f82983c17916d545a635181f322d14b7e0f8833125b947ae96f91ea985b05ec61652dd8d4a0e3a93ac4f924e9459e35285be8b7b459c2de4c6f8d4645a21f9c3f3088504760e681dd02392bee96f81f103d625da511ca2306c20db45024a2395ee0d7c50f4757a4521d5c8dd4a0994460d841b68a089447288c1af8afa8d1b10447e545578d3e31bc5ee40a38d1e1a342ab825525ba028c0f14c83990606fc1a5530583ee02ec8ba4097865e181c0ab8096a607016c11753018ad249c2363c6c72375285e1b18365142d4bc635092f09567038406f8ab2a5ff010c06b41b1827e06c297ec2dd1d7d25260f881e712914bee2a68588a5f3160c27152f78fae195a87cc6a721f131962bf91ae943b1a7c3038a1c804b181c0fb8c64802f005c01280d6a5eb0f040374c33802230ca979c08d0a8243224e1c5e113854b5e1bd92d697c305e45f052f18d2a2c52333c0390ccd4bbe15280e29f8309440564e1f9fb2387c20a8fc0a5bb029c96e50e58c56181c87252ed8d420e2a975ca1115d60d9c58a52e9a5d2286c1b08a02a5d347c41af8af2818f0de406349d9a3e22762973c51b07894b962088eaca48f15a492352e381de110a970c69f0d422c42076c0ed00dd49861979260a5bf07e40f681f312e54b762ab8254a5b7421429952af81da058c0374f8389924b6a576c2c71f05284e58b8a1306ce2bb27bdcfb91d120b3c7bd499f933e25cc1b789be94170d741b4836b141548460f3813f242147ae4dc81e714212f060ab8bc083630da495791eb03614b6e26585b096631a6c59852d98aaa101a96bc17921214b4e04e809b03c503ee008801301f5057e0af92c2a59b0a9487f81d5062d4b1634a84b28d8f1b1c93840c7893e031c8c44d4f8be61a7c6a752c382f641da95dc1cd062d4ade2448198a56b084418d52af83d60da41c552ad89aa136c2d852a98656292a8d3c317062a058c11e50f78d3204fc8d346f9a1ee1be2554c331247e17cc554529d8be62f72930c69503da498294bc20917514a261528356a4e708341088314a4c30dbc93051a783ce12cc3d787ad0dea432c8d38170a4c317cc6a7cd4f0965497693c862b06ce1ff432c45138a2614e2908cd0f06ce05e49085255806642ac2994c3f8b5630fa874c2ad06ad3fd67fa90e91fcd2f060f8813f06d22f02918c2a9062d17b634186890e8e17b2319c633030611ea333c4f3057d188e0f992170f5e1e7437a860702ae11bc9208171076600c403d45eda4360a542f6461f8c46199c30f52218c0e1882884c0fb03c543e60fc83692211353e3d787ad0fe21f5c30e866b21f12f865f084ac8f1b35243c68d4ea28b07cc0aa91448def055c37b51f7a3ee49c2883c331220d19760f9865ca42f1a7c2595145a28a12b28f1c13f065e1a7c8f192608cbb47dc32e5121a24212ca909c1f303de2572866c69f15392f868668be0a41f392c30d8e4ea3f70a9417651f186da44728f6c2a521fd478e0df9048a3b7055464146b58d961ad23a5c69f0e95474e303846e8e9707cc3a551d18d4612aa8e1c609065218822dcc6a30b7212ca7e6d20f02e138667e68e211c2a103c70c51b38c961ee28d8c12708c50cde19b871082071a7c0814715a53a1c52081c1f7096641440814c1f8a22307a729d0391ca6104481347a58f4a1d928d7c6830cf6198a8d3c1bf035943de3a38c8289631a642584f07a1ee47ec1d24df18d421bde0f891a6830b3be46f884111e0d01b6036823c828317cc92140978be61a5407084a503de18743fa87ef0dee1e440e492790f7205c40b984350246025c314813f028201cc0c286b8a35707cc30481550d3e12cc3d786f50e8e1fc46418171059e18728ccc6c900f5463e34a85f30c3946363048155217945de030805f0635459634f81f3096544de1098d50a25f18a43dc505da0ba08b277ec7250f0642ba778cef1081e3bf26bfc0311afd449e07287e2a20f07c4883511da29e42ec3b751078d4e)))) (q (q (ReplayFast.packedGroup 6 0x3ef29a9c8a3113e296c53c859b13c5396672c82df059539669a98e63059239629a9c2c705c23b629a5c36122394c56330865f0d211b1e1b386c6a60327948f88a849f83064c7e0512183da448297dc36124e1347620a84111a39153e54f8a9713222a343a28d408a9b15342a78690a5e305541949244a5cf03a42ce8436a57347c44a35109a5a64422952cc81093544ee1978a40a10713e49524d498b0a15ec2714af994ee288653383611541284e5388a5b1a9229b2503ca131442281c1b68af894430d7c5105065881e3f2a200c0f308013be698a92f11df2139c77b4f93953a0cbc5244b498d562d22604cc091c953b560d480c298e700fc84c4c218bc20a8a5f6c03b15a713ac28592a6833f067c091814a8c1f0d0c569824a88031004393460d8b4a4b9a239c3d90c1e183423683af08e611242c587b8940305ec5004baf83ee485a3c0d13b028d1dfe5d78d0a8e5f1cbc945412f882a3e5c95c84151f3210547cf84151f2e3e4c2ef841525f63e6c09780530a120e7c01784e7082610547ca840d08e22f2479e8207011a150438787090efe1afc22c9286825f105497d8f9b00a614242ef839f005e139c6398c7708263e542068bed08d21e045e1842d20ea3cf4103808d0a822f6c84187090d924a0413591cf0d7e1e4c0978c2100f51e062ef839f09ce1e143c087830e364194232800d0e1215042998ed51e792fb65f69286a5f710541e78f96a5730f446cb520384ae0a027c9c3c71f253b5612b8ed4a3df156423f8408a3af029421d8404a32f11fc9a2456589de177c2b2930a859b0b3416f82e31cf90b2e8cb82cb05ba3e428cbcea1058a3a1a68cc1551a32468a8c3c1e901761b9a5abc35f230d285e0bc8367035d28060f690ef23de11ea4fbc9f71416285c500422b8e7608142f081250e1a1ac41158b56a2fb17a415c41bb899a1622085c27b0479041608281bb0215456634e87670ed21fc43ed93530c4143a61bd81550df9411e2f885670cad406e0ea83569f071a6c0bd8b6a9e2703848cb4f038c220c6418d82a9067d343625991ef08f933fe1e3844882bf1a7c0af4cf98c7e43a2676c6972601339e02887e189d644c23a6c74d0fc116f62de914c852f0d9414b4ce38b26272262ccc591c9d2166521832f1505215e42c885700550a8609882a0996345647814c759f064bea62cd01f082a410a604d01b082a4102600c55108111a3670d868d1f792f56107820b04cd2e8690180c2968313c427584f5208d27d62758f128fbb1054786454989a6132c29c4545841e4d2a257c2a706250dd68ee81b685f312bc116429f9962300415d89f518120e041c2829f18b24a7c12d825919c633e45d0853f082613cc8be865519fd0a7e67f89f5053e0d0c63a816b181200e467687dd0e321bbc5f28bd4853f27d4604829f18ea05ac676803905f22f5467f87190dde2f9214fc29f13ea302417c8039013d0be660082bb13ea0854604429f8e220a7c83389f51576027a14fc7110e76300415d815b098615142a48541053e0be41bf838114b633e45a083751a1a29942e78ce69a1b1a948eb4c0187060dfc95c49f5a6d231d45ea812513ea0aec67f85e126d231d4130825704be343467c8c5918022e824facbd526d231d41c081d103b2097c6868cb1036e2e8416381a913e9343612b8d0d19614da60b5826119f24da4658517b840a01440b6917aa6d700dc0d480c4a6d333b467f8b8d17a94bb6285852e928b07c40fa8944a40b4be4331505d8a8215ca641c207011a1ac23f5d2050ff512de798912b261512d627b87eb26150cde2ef846484930cdc25b84b520ba092219bc2bf066e1c4425d906704910cde19b82be8e8b26444f6813f14910a5e19182970c1218ac3a287ef231d1d163a2874f190548be0f6921ea177453485d92dca36b037c91745ad870a16b43484191832a064232cc659236a4bb20d8c32b036106460c8802aa36f46dc1c545ab877e16ac223448583ae12129b3c6390909467e0cb919e8c7b18f432084e2a6cb03bc223515d89ea45729b1c28500d9107616d841c96571284251849f165545761d5915d08bf177c25084a308bd0eb625084a30bbe0eb48ae845ea6c3097c61343eb894a128429f83ea876f129425183b69aa709846a944618942128c0938460a6bf097c5db4095a0ce0254125817d0d610a862f382a0a58f14fc1f851f38a1601443b892c70e3a48b2237d0ef23e611ba9aec65509de15b2940c0e925014d6e8bf84c923251be60918121024a1be28cec57723392f260558bc8a6b317a415953578a3208fa4a0c1e703d225028b1c0e922c54d561b68c2ca5f315e497c51d382ae474a8b5d16b25b94d4e33885c0a6a30cc48a5534f89ea1e9c2f089d4968f10545a3534d8a3e1a429a5c20d050147068e0831aa69307d41c652818b3a473c94082748e7312941be859d0e7209d292fd25f020d4d1e2c89184a68b156420153438a6a14dc861534199e6473c940c7910e6d053627c81272501051e0a68003028d336e3518cdaa67f070421a4b09824e04947cc4ae986c22782507ca0f15d20d9c58452eb93c629e41b38a5a94430d845104a2394464baa99bc6a30d322c5a03bc03100ed422e277908a971b00dc5c6531784a24cda978c4f9262d47ae2b091eaa5c31a7c978494983de2522918c69d25c1476e3089230a347) (q (ReplayFast.packedGroup 6 0x1e8c0bd847b21521ebc3ce849f072e00a40ae816f270a040c06c81c50126037c07080dd1032236446f800f249e11cc3cc8c2a82df1a640f684b30f561d3c19982eb052a0a94687889c820707b434c84b30f6e127c874813d02721ebc3f88397270a207483b815702a6059c0b285e308c61e64081808f001d0576146882e80530e1c9bb88e706fa00a406f828d108500a683b81571251008634c81ed09661eb4865839726aa30b49bb88a506ce008441288e7120a0a344218159051e24e2010c69902f607b425987ad21964d549bb8c2d0c52229401081ab016e1eac3d190a9011e0d9c23d87d70f5e1e7437a8397051e009c0ab91d308ae11640b7807301fe41dc1be8673103223944e48c6f0d7e411c284853f0e11009e1cb882111fe249c0ac88e080430084146828f1081008634c84b30f66127c146883106fa164c9bd401991aa001434c81ed09661eb486587ab0f460aec0148021004e0064434817f10ae121c430862902f642a40df847b104e05749aa939a82bb21a40ae836d2735057634c81ed22ea00dc047815c837f1a640f684b30f5a432c3d587a3057618a40bd90a908f606fc05b80b102ba4d546169377114a213c0e1836710a1070e40a839702b20a3c433415d902a1a640f684b30f5a1f5c0cd8397024e06a40a4921f0cb6423437486eb0bde14fc3ca870d0d621f3c231860502ba0ed4237909e837f1a640f684b30f5a432c0bd819b249606ac1b69377108a22920bfc69903da12cc3d690cb03360e8c206817f104e4dcc4288181a33e126a0bfc17f25c6216a0bfc69903da12cc3d687d721961eac3d1878b07464e3c430919f10a20d9c50b937119da104c43391cf0516213a002c84d119a0014006c6f50f5e4592002c1f311aa1a6415d839707420e8c0c0822d0aca125424584b30f5e1eac3f887a3000a180c302860710422454491800d0c3e17c40df924502e200c40bf86e90dda1df4386877707be0eac941900a82ff052c843817f22b5003630389150cd607cc34c84b30f6e1db43d687d70c2e195c2b48927051e4bda002c1f30d3212cc3d787f10f3a0e8c31081c3000a003410282091046208440f81571a82474c922814b0dd21bb43be87771786202c1ed8f951e5a0c047dd41c38d3207cc25987af0fe218742f885ef0c421eac3d1879d072e070c3368505037e49140b88031038e494c48a892322b611e409183df22c2052a0e3c0310a0a049c84386e90efa1e5438684630b2a2f0c8e941bf872e06fc0ab8151122a248c8ad918b08c60f7c93541c38d3207cc25987af0fe2188430e87ab0f461e743d9849f038622042cb8173038e055c40b488183e61a6425987ab093e05c46a081c7102f44bc49141c3a4a6248c314915b03861efa2cbc0310bde1ebc3ce87b3072e0e8c09390870dd21bb43be87950eee0cdc231880b0c52474c3df8053178633841f286b08acb07cc34c8397102e4d444408157248a05c401884b30f5e1eac3ce87f10f16474c92985e30c3a18842848053024e17c484386e90efa1e5438686b10fda0cdc1f480e50b2a10d2116c1f311aa1a6418e833126ee2294438849509661ec43ed8891186a1ab446388ad24f506060c08329113106060f9869909661ebc3f8818125e205cc0ab88f4830307cc34c849f05760e5c3a381810bc608b40aa86092346470c92481710c3a082409284e90a16014401890870dd21c7439d870d096631ec61087ab0b2e49e2116c6990302178c3ce81f305760e5c43b881d092a12cc47987ad0f1208b4093803102961ba437686ef0f2a1ddc3f4846323a62f7491085091aa217c42b28b71082d178e2f185ef0c3908b66a088f483031d1c3ce81f30576494c0c0817102aa23d20c0c1f30d32127c01884b30f561edc116812302961ba439d81811246060c47a8c218c12468c610861c83030e5c1d1919f091621ec40b887703023354924422d8f4600c41d1915b1246467c245887b26a221dc93c8621234643a4924826f0a0a0494026822d02961bbc39248458d322114427918903da06a414687b1238a209a9a8c60711012d2e2ce8b4aa5ef4d44452522fa5ee1eb290fd22f243e07cc422539b851a229282cc5e720b14e661bb837d26ee238a9cbc5910b264e56490936d11c5244e07080df12254e4e2088ff6a4ef04bc70542fda4ee0bf29c8c0bb18794e3e1ed90a891af0ddc1be937711ad4e360ed8690a0b304c41a182a320b241ea9c5c18b06a53cc627c8f30a38f080c01c808f238d282e070938b11d24db446b49f793ee282a456c8ad118d4e2e06f80e910664b8c47450a7806613cc85382bea71314fc207856ea0370a9418a83130d02406a489c8dd26da244a9c3c4f10ade423c3fd5035a06a01f2456c8ad0ad223529b3d36712554c0e2889302a70b0dec1be88d8a5c70e841d1844f25c54d9e1d19366a707037c9c0c1f7020d4dfe06f923383ee48cc25942cd865e2332165c2cd05954df6184823ea6f71efc3038838a6f307dc6375377850622929bac59118dd4dce05d8a16a6e30d9c938513583ee44d29b7cae30f6245325fdc0bb17f54db62d783a1074603e4224507181f241c2980c17903da1a7c8c487af0f561eb43f8874f219642dc0d682c1059e490a949c56918dd493e0f992c5249e468a6f6d30114fd06166f6818493ef0db44fb4a0b93ee282c949536997f2) (ReplayFast.packedGroup 6 0x84410782170b46240426f847b0416083407e80bb002e37cc133826d0afe24bc1a58b56835f08440f5820f042e168c48081790416161c13380af019e20ec0d7876b26921a8449941af8e0206ba2cac8fb02f221f22c4c565223e22822b2c211041e085c2d1847b06fa0a34147889b10da22ec46188b1109220b40bc86a301be4202174c21104160ba226fc4cf051e133c23d88bb11860a3441684d1a1e21cdc3d9914c899f22841cbc397099e0d7c43644cfa23e22ea23cc59318dd0e5e108820f042e168c44d435b988a148a1a5c7690fb61dac372847b0416083c8b385651a21091e1a582470699085e1ad8595042e0e5c45088d11136187c14885f10c5615844688595114222ec0fc91b8872f085c1ad859508f609a414984790b2a21e445088d11136179c43642178b2a228410b835b0b2a11ec134820b09a2137c10784cf0526162413380cd10f20e5c7fe44cf86b60a44105820f11a2226c30f882d0d36133c3b287d70c0a099c2b092fa8c0b20b423d80af20f9085e1ad847b0416083c302864d0b9e234444d829104ce20b405782168c9b165423d82690416134426f820f05261624311c11504cd187e4688361113518162ca88a08be311ec134820b041e2eb413345e792221d943eb869b02f2082c10792fb0aca2daa2cbc76b0f22473a1adc8d10422083c1a9818b0b2a165c1ad45e3882200ec948459791420db4436435b8b2a0844107835303160d54312835b0416228445a886d03d63e0c2b291b88b2b0a3414788bb08f6082c107882d118607dc2c98c3d18de15962b089a2848f091c2f2447b911a11ec142882c88f711ec4468283114113868b287af0fe22f740ab82cf24c511ee45d81f7221e223423d80e109c2223445d856506be0d842c888d110da165421a878b0f5645322cac491116a0f6c24c88a88acb0a1c46144e189c2223223dc47b115d1386270889a8a8b07d496e44e18422083c1a9835503ae1a0c2a244dd8b9610aa26bc1f5268d133e1b0934888f703e42d7854488f303542c08bd486271dac3d99256848b0c54189867904890d6e0cb835a88e7084410785a288b316a414043df866630d21dac74724a2468a1d1d2210c9a474a1d0c50b09da14c21cbc8a9118615a44684377a61a36842f38dca86b70844107864506b50b360f8916b10bd0a2e27a83aa848b0734863422d806a40d20e3c69f0955070e31d9110837f40f488c9017082638f20bfc6b500f905c60f892dc827b14ac8514029a0d62a8a013c3b108b24322002c005119900662758d510a124402002c005116500361b19300800b2134002800d091222da006c8bf000a055c00c86070c921a7c0f9802701fa00340148173242e1ebc3ce87f124a6474c30e862108ae014c274813d0bfa1fa4368862280530c7419881ff1149009e0148027003200140f981570946485c0b887af0e8e1eac415817f037e1b0407080df10fe4db443941bf82ea060c43d90ff23da0a548d1887682ff0ddc1be937710e505c60f992170f5e1e7492984570f6e1a7c0ab84a302f605c496190e906ee0de41be9377114a236c08188d882e3124c41781f3242e1ebc3ce91d300aa1ec4571869f0c92244c07080bb209205c42ab813d143905c60b68104827b13a496487ec8053055c0138019000a122446b8875005223ac41988ef0d3e282c96140298032009c43a815703ce23bc59d869f1036235c0028649072e4b8c474817f24ca155c50e813d027212242ef84e911d617f489392c2804f125c0024019909a055c1978607000a006445286a103e22f0401391f5065e1bd43f8817105c21872013c1f10d420cbc1c5876b0f66125c8a788848033001424b8005003204fc4384019851a009c0ab832f094605c437a87af242e0a340138885273220f400c8fcd02ea05ec9b3402783ce07bc4154005800a2352010c36b223d001600281c7004221a443181bf231e1fd43d986950955008600281c7038608b445288cd00420a3c0f985f30d2a09a46a784b306ca1ebc3f88bdd051a009c41c40218516221411688a5119a008414789308043122c34a849500520084495422d800a071c1b5822d04890a2e00281c706de43dc49a813f06de17cc75041c7919a0cbc42641c3800a070c6ac9377109e0cbc47341c3800a071c43488e703864dda122d11d1269071e00286950be6071c1b582450c0e490c55487f70eda1dbc431424589c2133c26e84d710ba08b61b585f30d2a2aa40f8866b0cb1071e2f99377109e238c47081f30c0e31e2002c005112d070e91f876b0f66453c49a41bf89c2133c26e84d70c0e21720bfc2cd112d05be0f992c4800b001445f415d8d5a30d2010c021123900a63038924804318a42508569272e4e643dc87bf0fb20084490936d24f6238a010c7910ec20f6c99f918a8033038406f9394800b0e8c002819b003210340c0801911aa001434c81ed09661eb43eb90cb113a0d9c50b93710ac23b4200cc01911aa001434c81ed09661eb486587ab0e9e066c24f82bb072e0e8c010802926ee22940ae881f11ba245c1be919f11fa0d9c3158a171a1e46ec0bc8093243e00dc2f0824523be1b04489828d106d057624388b682070ccc15282ea81270d9c8914029a3e20cc448f84871259008634c81ed09661edc3b6802112222292010c38726ee008409e81390c521a640f684b30f56))) (q (q (ReplayFast.packedGroup 6 0x76c0b68c0f079e2f8a0edc25f169a2d445bd8b6f10da2e2c145877b0de22f945b441d383b6074c13088751a05076e0e9826103be303c17986850cfa21b467e8cb50cc6340c273865503b6109c67541db80c6129c24d819b0a8633c20e9c25f03be0bcc607826103a62d345dc8bb31756202c3bb87d521162e7a0e9c1df181e00fc1cc826105e6076c3b881d30aba117442784b718ce34fc0938c82896f077c17982610732076c3b8845d109e1dec3788c0f007e12dc6308cc503522d1a25bc063024e052c64181a918ad117603f8b8b16f62e0c5ad83ed8bbe2f6a0edc80b101a2e0a0e9c1df181e0bcc130803f00c61a1433e81d303b6129c0db86630bc6126c427880b081a1dc43bd86f10db60fb40d4814b00124daa1f6c7950f0e13ac01f807f00c62cfc6688cbb19b2331419c808f0a7e177c09384b7210e0cdc8d883ed2612052434a864b03ce0674102842f08b9178e5b48b8b16f62dcc5f287bd10f1077e12f81df05ca09841e585e303a6076c0db886d00c61a1433e84a70cc6126c20683cf085615743458875051613d43b8877b0eee1bc43ea87ff166e052c43b8b69173e32dc62b8053190521de0d48bb321162eaa3ffc06317a62fa43ff8bee8d1733643458bf690eb32d45ec8ba319fa2e3467841df89fa1a140ed82230022004c00a804704c2095c1ac81de8d1732346aa8bb9265a31aa0efc1df09bb4644143911a83bf074c0ed81b70d0a077c33e868b094e12a4331849b06760c6c15b84d509b614e420583cf09b9178e1cc839b19bd145e89b930280c7145c0318c2919b20b745fb451780c6145c60382e317a5145e03182df05c22ef227fd06904cb1954831406380c621dc646806305761a140ed84a70952099412b835909fe45bc27e822310da00440098015008e145c15b8d1509b62fdc6a28bb918d62e2c681839b00a6102c09381a91906348436a85e289ff095c132806310ea303c01b81a909fe0bcc6a28c6b1716340c1cf8127040e02344279171101513fe15d84ff18d6340c5a38d5490eb018c43a487989d63322132ccd900c721e460782e110fa2e7c12e8c57040e21e460782e110fa2e7c1328cd1198a177c1cf82f300fe21ec5ed877100c62da44058cb480c721e460782e1198a177c1cf82f3057645fc65a84c90032018c65b487d90f2303c1708cc5024e177c1cf82f309d201fc15d803704ae315c103808d10f61c3438487710d7e213c5b484ff196a2034668487b894e12a42a0854b19a2108465d4879857613f411180110a2e011c8b7886d10f20b846628b69196a2e7c65b839f024e13d402983ab0ee2320c12b8c5690f30aec27e8223008e45bc4368bd317b22e3c27a83ab0eea1f3c43c826117dd21e627a8655082a2b7c82e8bc490ef21dc16482c717ed21de5e982cf19b121d612f8bb890e70b3c8944853806201f423b885290e30f3c64f486d90da00fc01a8b5090db2f640188b6e90d30f3c60c45178952145c1e2486789d61e0601f878090cb0a041494863807e052c3de83a690c3177c60e485f8bfa130c852485da35a2e4242dc2cf269d0a76844803f0539215e027817e90a7014422e485182ae498a427c05100a61172426c5df19e1212607091ca908b31fc4b8836112e5210e02191f89083178427786550a8217f43f190670e76183a014c029250d20fe27c8a18907b320415c483b8b264a4a41cc6970ad249ea3b0c761215120de36a9290904f05ec915464581be44d2035c15502ae209a033c06b00cd065e0cb8645251120d677782cf1da520ce07b802a90632084114482f82f607b4686482d850e4a7a415d2cf077520a60938464904f3bf498148258ab6138a28dc51b2699208e8378c1e800b00146a44821800a4be240fc005240918f6002863c832300140c84375800a0dd240ec00523b9206e00291a4903300149a14817800a467240ac005187d2016002924c8feb001456845a1800a16823b7c00521851d9600289bc8057001401544e3800a138a210c42119151ad62cd92288d5b180c386467389e20ea232ec1250bc22ae21c4c1f10711196e0ec938c8b2b07b42ca46598d2e4792326c1f5071d187e1c389f68c0b07e485d45f189f227d22f3c1f9128912be0b084ae88f71a9c99b44018b4e1002078c00504d211ec07845a386f646322cac69923ed162634c865c8acb07cc8f144df80724a6a0d8c1f10361133e1b790f6876b0cc46f8439786f642421a5c0f725e9085e19791aa802f005c24b821685d304bc70340ef81de1c9a107c157243106be8b283b50f5d005e45d8589035e127c267828d06960ba400b84df0422083c10b85a308f60df4481883f068a0d0c06f89371a3221921a5c0170422083c10b85a30696159443642e98422083c10b85a308f60df41cb82e90bce0a3c148887d0b2a20d406f890910a6243c0ab8d2285d30e5c00b8211041e085c2d18901110623dc485836305d223b22f3c397002e084410782170b4621b42c4890311f224341b188f105d30ccc1744589872e228400b84df0422083c10b85a3051a20b4351847b06fa037c44d88b110920d14840456586be226a1a5c28f114106be0fc81f703da21f41468828802f083c23d820b0aca16244858883002e20ec148892f0b261a940d780af04ce158440241af8422083c10b85a3260e240200bc5890aca242c44181af1236) (ReplayFast.packedGroup 6 0x187e30f92ea923f1a6491784b2923b429c774459586ce165248dc0a90809245e29b84e29153063445446398c7204ea48ac179169522a60ec865b031622a2489cd7d17f236aa487cffd1c5210547f0401980323fb22b7c4f1267215ba0e9c03903a51c5638a821c83c7056c0f1490d8bae42b463e46838cee1a0c2eb490b83aa02b43b2419383aa064c2f5831a9213474c5374195869e04d415c4193832a064c323490587061d94015807f026a0c6a481c1910c811ce6074873892030bb489982b8864b263c539832514a523fe5398a9914c627ac350930691fb00fc6e848fb996237ba1dac157076923e66f68a6a91ef0e0403f48f59b7236ac6b890dd1b2923ce33c8bf291e30c6418d82e5067d00661cd8fe11eae3fec74d8fff1e8200647c448ef8eca0cf200cc541003123b6240840a91d70e0c271887b07de469a474cad710262b22473ca6b14fe29ec6508a2c91cb237471348e3814e00aa470ca7f223e29aa46fd0d721cd236e46d900891bb104c82648db9fce3a7c0ed8f8e91b33edc70984151f61235e4bf8985065a264a46ac77b075523464c38a7f1506016453548cd8a2a1852463c84512f5230e3548662917f0fbc1764869949626849208ad68fdb21a43f682d91d7d22ee43d831a916f157c27148b594c618ac54d46218d3a1882459c69f0d2a2cba458c4f509f247ac78a48859336473c4e5414d82da05320efc3810276077c44248ad8d0222b2457cb1115f605cc37a87af212522b62af887a915311a432348a58a4a138a1fac3f50e4d228633e8238913b21ec09d489b930e279409f8a42913337bc8f38e34912f0c9452c489194f226545509107153522360f681e912b9221631f84e2910707cc49f40298c3600a2440d0430c36410243fd2e51d6d21f66ee8de3081e377a43dc6130c22138a2acc559027521e621c90d690ef27540a54875a0ea390a00cc5e1003121ce1cd839d1fd5206640c866290e314849be486d836a06cc03f48698fda3982430d319067d21762858f2490a73ee41718e88855f0abc27147a18f423ffa427c4eb254d213616d8eee908718f41a8483f8b3a489241ac0a900fd1ffe01b86ef0db2455a3f6c2d705b63c3a3d3d2ab19061b523d0c2e31d351e5e1f782b48407080c10282071d92095c78d43518ab2102a12ac35104a91a4631c819887f306441fc80ac8d17064c342c18f005519060548408826f058409b42cb859620d472e448587fa1904242844881e303c4140467d80d2019403f461983ae435c82785a7088d17a6146833c8bc713a482a45ad9fce479c776455d89ea45022a6c2cf217d151e3d387bd0515148e0fe913280cf0b8c8f3405580aa019a28dc05523f1131602a88428953015428d44a780aa4d6224ec055221111a602a854c88cb015498a443380aa45f2218c0550b5910be02a8c4c88530154969442180aa329a20ec0550f2d0fbe02a85e887d3015491e435b80aa4732179c055219d078e02a910283bf015485a413b80aa1a4203fc05503c5018e021813a8007002400180c080b30cc4409405580fe01641ea82f309d60f341e88d07168a01c4031849d17c600fc34283ab1a6e349c3b8877b0eee177c093877d0f2a1bc43ea8463066e052c20e930b08d205ec0f381730de61e8c36090a900aa10c43f6407f80fe33aa0e9c9ff17d501fe1e8805983a601fc60681d300fe2d5402c8b9303be21a417941df977a0e640178b3900c6213c27587a102d21ffc20683ab185230743b8877b0eee218409387870f2a1bc43ea9309236211942fe814b190618640bd862917fe1574609808f0d62131410283ef085e10ca03fc1df17b201fc019820300b2074c03184a709520fa42108ba319ca0e740478d0319e213dc093842905e6213c1ad44298952129c2108ce5073a018c1e58cdf00a6471a1f4c3e9174633f403191490e321b6437784f3006633c41cf8127085233948e38bc700e60522214c41b19d50fa603184a7174633f468190e319e2452442681270e2e2ff43ea854680ff2dbc02c8b4d00c62174798880d16e62dfc5c1405980b22dd45bd8b8b0bbe2dbc0e98b5500c620fc5b4865508522e0a02cc1d300c6016467591e7183101660e9867d0d160bcc427807f00c6109c43680590ffe080c27685230bc61c4438c871b0f2a0e746818cf1109a049c232870b07d21afa3ffc063094e3034275880b185230743bd877710c2049c37887d50bfa14b40a547a180c63034275913918391a2e43481df079e33aa342c0632272349a33ec67d03a62dcc6728c131a2e178c1e782f28bc713e4031884f215603f42f1467d894e12a44a145e389f2018c254807f0a462fe4389840d0d6e4afc22a44b782f6448222ec27704cd0e8e266853883bf018c8f341db89ea21ca0e9c1d303b6328c0e981db195a177c5b08063093a32545e5886d09ea42c414581270ee21dec3bb91150e3a1e5437887d502d220a48d8814b0bfa05ec34a81df075e2f7c1d191d300a217d455f87a12262037c87441df894e018c0e981db195a177c64a84f516c221b414587770faa17f43248bcb024e1dec378814b0336126c3b88795105218a4858869502f646c488a81690efa2cf464b887105e60f5c5e1841b085e32620edc1df03b611741798c0f10a6264c369861b0ef6202c681445d879e077c0318be31a6e349c9908cea83bf)) (q (ReplayFast.packedGroup 6 0x168429284bf116d16165788361164912fe02189c513ea2e521c5c33d071612fc721455f8bae42b496c44bf84ce0bb4152882c8717140419e831d00e20e2c00b826705da090c15482a50b424a7c2eb84410d2612fc4b48aff1a362bf225fc5e710910e2e19e88f3138a10ac243890d0cf64c6c29284be87132bec48a838b07121dac4eb89d10ec225da25fcb4704cd1166143810c84f304341e685cd0b8a0cf400b85770afa21ec40b82ec821b0f5422c8585079a04c41499239067a26844e280170a0212fc59e931b05da04343fa8489092e0c0c18282a50cee14942028199040201fc27182790abd12fe35785850a021164086c3cd02620a4c91c8269067a0aec4e2801726360bb418282a90fea149409d84e3162a156c08684be849f1fd4140824f10f6229222cc4930d5e0f342c2850102620a4c19e89c5002e48e4176931b060a0aa43fa813b0a4a210c271842b0ab6043622c81cf021916161e68131052648e4134833d05762714131825b0b0a2f3c25f45858526005c2c2857b10f60bb498d82a90fea149400245a78afe31942eb44df9f3215347544469915e25e44e943759f8200aa0c9cb07155e2c3c3c68aee82630cfc08b810f0262020c0408017067a238c17641318262044c13341318106020400b811702260dd412d80830102005c0878117067e2d2c01582bb067a0bc42b0811305220f3426f819308864d942d389030b1627cc03f92ef060604c47748a07191e288a0c9c33f067a064c17683051615064e26f80830102005c0878117067e0cf414886af163a0a148c982ed060a064c23485b089bf2bec0418081021e045c19f833d02260a4407e8017081a0aec2b0849305da4c6c35782a50326162c5a884df1dd12d465038c6f14452d3673a8ea70c7e37825a5c13305d9137e5fc84de859739641654b478a020bb4154910c85433e141508fe28263479c4928fe31f0a3fa4712813100722df25a2c8fb23ce24947f044df9ea6137c7124b3f94122852246c48d08cd2cf615482ec83270c0c099830500fe00ac2348193027512fe46884bf11f5238e181813311c601fa25fd1e7203e40447b084bf1d4d21261c788130ec6434c4b68ab110922c6a41ec1d5143d1316266883c821b075c08684c485bb0b745c848ad8d1222b2593ca4b147a0ca44bf4b1f856e4ab42174b01807e44f24e3c87123263b9c396813a925700ac099c13312550ed65938b01138e0ed458f43f787ee066242cc859130d21fe4c7896f12fe260c258899490fb21f443f8413082a3a9252bc555080523de5208813148d04d609a813311ee0aca3eec55508110c861908a568c733bd43ee8dee8ab31aac31c45558aaa156258ad2d916292ce680f92751e1d2cde76f87ed26d12cbe0fd913291af235c597833125512cbe89d8a76963b13249604b0380822c0a58bc66d237122761c1889c962b1ea409d4b138af221ec5854b11960640647cb901f1d4e049c5be4b0da3ce3c3c8f38ed71e1639846a891170a992c2e4f9846495471a748c34897912e29e24ecca5d14d60d8454249bb93222a8c53a497992f227644dd4b0597f223f601d88fc960700e401e8ddc95d719548ea47ff83521ffa574d29f08550e8e26a83a295ab0d845314ad193060d844ca48a983f606dc0ec846511512ae642289be83a307440db4aad93da2a7c54b859514c92aa640a84468ebf1d7c1b84aa386622a72457c389115e2c5a0ddc4db0375268600a9104902f0c041f7881690d321a456a815713410be609282f894b30a941aa4a1f839a06da420c2c91081138634f84e0942310545084a19802e0dd22a3c03f0a8d18fe01d8b46855b18fc15648b38d3a22ca242c5a7090906562f5819483c708940f14a17806245ea17cc20505f11fae01a87ea89c30cbc2704a118a824e1a505c37b1a31025610380948df30dec37c4a058d3a411a0afc37b02bd2016939880493ef111403649f5836a06cc26248178afa005c40b85a10a49275619e89c5002e011488588ef11e1272e16e82df1d25271600990b290eb103443a49bda0ca3f4a129c18f04a526de7a38fb70a8215ba45bc017116d1fb63f6926e91db23b421549458856121c2054943928625141b5836d13f926ce5398a470656263a48acb1516261a5457d8915137126b635892ca922b2c2c5568b1315d62c145088b150c0e055c1be8914934723fc88e8a5b17c2278a4cdc33113c524e649c8a4691f34c7447c499788061014269801b047925ee5398a990662263a37bcb1d15fe1bdc4e249719dbe420c7de4945959a0dbc5084943943e2c541b48adc927327ac54d898f2422298a49bcaad160a2bac3c68b0c926b1a7c58c4825904a04ea40dd273103524ce4db89ad132e1e344d9456da11e15b2498d11d095a1ebc3d586f50f1649144cb91cf136524be53f911d14d5094e00b825306b124b6481807e925704d403f49219242288a156c2ad06a9249e6d284151b4d24869748920924b249c4924897912e2652494c92912562b341b18aea9257310c1b48ac4925328446218a04924f4bac1b6835f14d124964f88ae913c50a5e5298a9b148e2a6414b8a628d371a6c8db49158c5624521abca4715360dbc4f542af813e22fa129c253055e0d5a241c483093506460c8849a916f168445b4923924635942078d68924710542088dc492432b9c50683671605) (ReplayFast.packedGroup 6 0xec84b8311a11e426210cc28f031e0bbc46b83110b9e098c10c4311851e0bbc46b818f06222114143828f052202bc12c835b089a157c4ae8a99146a29cc350864d230634422afc81314ee254c4bb8bae86b7103434188f3118e3ecc050855f0d520d6c4ba923b0b36204c14b4311851e0bbc46b818f124208640c7828f05de096449088d70b660c4210cc5b31fa23b7c27688c304320afa422c84504cd20662d988189243114446845a78d52169a48eca7f150a27942ca8a5c9227077448548f993de0ca44ef48c38e261adc297850b1e3d0296052807e914b165451d4885953621264098a78908b103499d8e19089a41d240ccfd11f7a3c7c5f68e1a8c2b230c24493448baf48ec64093448b5b43ec640891a8b0b200480d88d68adf0c640ea8a1f063112e616482e11cf5119e2338db1168200d41d587710ee61c7435b922d0a5e3ca2233cfe31d2a36ac791839f024e285a22cc6810a490c4618884590a8215bc7de43119e9e3d241888f1688b33f647e18f21062312e456942538bae0f5c02a860c831f0a1c14785cb079614dc29a85d10b8e174c129819b092a063c46b897b263a0c4440c82ef04be095c72183d90c3206dc0f281cf189e06446de84ad0f561e2c8b98ad102da2d3475e418f88ce174c2e58253092a14dc29a85d10b8e149c40c828f0522063c12c933b0049063e2c28fb30b36204c22c818e8b37290452d836514f1161600b81df0d0248ea233c5d30b96094c24a828f0a6e14d42e885c70b662064177825f04ae4cec4528311126e1612188c18b0c29094e2e8828f04a6200446b85cb0ba616cc40c901b0622097c12b89251b623ff47f08e2914223d5a188c2ef11ad094e18882530b9617442e98819051e0d6c12c933b11f10d6e7d9896909350c46129828f0b960f2c29b85350ba2171c2e980170b662064177825f04ae087c99d88a51242077c34082aa84a70a3c57d825312f614d414385370b8e0a4400b85d1051e200447588d70576172c2e985b31032406c188825f04ae1e84492911f0406064425688a314b6166c53c43119002235c80d853b057610342d98925122624742d64253881a172c143828f0a6e14d42e885c70ba6149c00b85b3108a094c12f82570856124c44288a51286204c4cf83111a3e180430386090aaa23ac570431194962c642678a1484a721142068287051e172c1e585370a6a17442e385d30b662064129831104b22ba2188c61f1149094e00b81df0d02094c18882670856121c233910d189e075c1ad43118d020e0412c80cb01a60d541ac802b07de0ad418889a8908b10342e5828f0a6e14d42e885c70ba6149c00b85b305de097c12b842b0926221445282eb07de138c4248555203618040a7c8451446347c0a7493b83ee07b449d49b1a16e27824d7cfbd17f23b7a40cc01710310aae98b835505560d6401581d51353075c0374981850e01b24bcc4ad12ef41449c0925901be28ba4bac0d10192206a4b4cc810c3d24de4098a6a926710a406b4931802e1dbc888490d95a22612481c9af138226a496b89748c2b005c67c81df20361852190c321164d238e02390f28adb13c42b683aa804b255453f8a83004a29f2466c25f05dd231e4de8fbc915f005c1c081df0d0222dc1f78354908b211446389bf06be26c2452c9b71f61221614f8b9b18a232a45088b5e829f28240a7467d803a19f2429c4131f95212627188cd0aa903de22380f72321210e4af893d12ba255c9099374850316bc140481786522942140c0f905011e8649e89610662254a37bc5cb0ba6390a33ec01b033219f233bc87b062917fe8d3906c8bf313ac2788fd8897300d401f8d6e828f06a40a3447b8bfe12e42fc446993ee4492191d26715190c86190899306462602190c32f0641110e4298eda876b04cc15b438f86fe148c0db8b1f03ae18642214389902a1102075c67701d5064e96e838f24622cb20c8cfe11eae3ff431f8e28831f2b141b08adc829f2cfc5778367163104de977868506a503ae08680450f42045c19f825f01022864172833d079a0464087829104ae098418e807101d64cac4f98447026e008c0b08c39092610147219313029d04de2448081041601140158119021e27cc223826104ae4cac08b825f14320f5409b8468829f0ed453588130d4a1bda09bcafb050a046408b810f00e2124c9898e4307b202a49a2807f0cc6053c34981371266064c9208936826f204c1c787670ed61bd43c88173110903ae08680450f42045c19f825f010228641ea822105ca0cf41e682850232043c148825704c2082c18e86af01d600ac3b281371872063c0c889c708563c0c1ec8aa908d2281c511847b102647440e29227141d03ae08c8117021e020450c83d5050a0a44977838901d6053c23d846980323ff21c4cb2b15f601c424d842b19ee0f64054807f029e11ec2348389126224521c4c8130d4a0e2223dc071144611ec409914315711e860868257008a0984885808500be017419e833f13aa0b948e0829307aa1d861e888f2821b043433bc383067904361e8810c8b6310ac23f8350898b0d8457a44bf98021314950445986ba0dac4098af687173ba48f38fe084f30b7c97e41318f423ba2086c33f07aa043419e8131138a005c1e6827908b20e2c02182fb0eca3c0c25f45858b0a2bfa25fc25905f61a0c47980170a02))))) (q (q (q (ReplayFast.packedGroup 6 0x3c41c8828d05060ccc0c3849b19020aec10a8899042e2ab448e85930176276a078c279021a057c58e90c507ae09841b982ed21b6098c024825b0ac20c7419e91fb054e0aec1c58925121a30dc9098293108622140788a730b1610921b9c27904c2324419f828306e510f61b7836315e510968b484c484f3057c130826304f20a141468453089e046c08886af037631d419f833d05da0e0c181830500fe04ec45484828697208c18d427982be043412d826104c6158418e84250376012425a8391050609e41768333052a061c24d8c81155a247428f843d0956323c3d785930e8e28c490d8a2684f3098412d8425096a0dfc141839108aa005c1318561063a0cec49682cb052a0c04181834b04f2286423a81810a9e133c49c914d191e10f43d685930fae276c5148a3b06de49c20c3c187120112d619f833d263626fa23ac60b10fd10f645986990d462cca079c0f310650c8e5648a0d06c62b9a10ac4b50a3e323c54e8991035e29520afc64105760c8c141839304c604340af84a9002e098432f82ed13520f5c21e8431042a208221ec26304c2355c2548587002e15841eb83bf10420fbc2c5843d08ea12d2320c32305060a340af826106e71584098892c86470cf40af837304c20c8c00b89c686e70cf4149826304c204342c1857902be0c8c254801710f6005c2328b3d0fe90c8e18e813111ed057e1b98283051a0dfc0af85790b0e160c00b8561063a0cec43d849708ca162c25a851f191e2a744c887450645147e32089ea86e7057c19f42ab90262b6c4a18aa682bf0f3c2c38649021a09841318561063a0aec155851f06fe0e1c1c8828d07260a0c1998489092e115434882ed078e10b4595815f057210cc2c58373096b29fc6478a8086e7162c1b989eb191e27b21b9c58b111a19042568c8f2651057e14a8561023e008c0998c0101b2057c4f2894112062a0c5308a0b14a1057e6ab84b51aae057c1b987590eba1df437787790296190c2f883aa82bf223432084ad0f622b8c0af80bb2701057e4b08959129e057c4ad464192ba2a5c51a8aa315310aae086801704b609841318381055a18ec41080490cc2078c155451f8a3e098459e833c896b19046f48fe9096a3f8a28fc0171042198432f81e3079e15e42c3858304b60f1c19e89bf10f627cc29244a9870a26f2218c51f095210c44de48fb8b261644517464191f619040338de8937b0dfc4de48fba72638ba408d08310223a5223ac649002e098413188fb210625dc10e829f1fc21c5c25487d5104217642fe8eaf204a11d471e49c78706160c58949c1811a1faa4dfc293050211524ded0d1052526de1cc839f203126a621090c4869f01fc1a783b4933f45640b849778be213dc276902892eb03c4149496995362b5453949438b2645a2421c293050203c42c58843102607dc6378a74832b4ac40ca42ab89520aaa0cac23b114206540f1492d9492291c4a68a2510d3164c9bc47ff86fa46d2320cddb08223a6210ad2ad117d043610a8261021908561e88214874f3f8493a8ee8871f41bc9814215874e03ac141843b00e2098418e82150b0e125c0988640842b0f541e683a701d60a0c1c98391134210ec178825b04c2098c10a81bb071e0b2c5868b111de90e3e1c792a5056d19063208868842b0984131840d026208521d3c261074e0436146810c874f0f441d344bf9ec23e5c808905920310e9e4e289a104c20cec12d82630ffe0bb41d384bf11f6420c80f90191fc23a9c71a84f708eb049c23a44bf9802122425f47ff84c20cec131840d074f0aec10ac2151dd23bd458283a70ef61bc478788991e122f94730421596062fe410a87191c6a3a9c3ff8fe08c87399c4438ea28c832924523894d144a4e444ee45518aa2190209ac135056910ee19980ea84f3154421d892c826304c413c8f0f05c2398224ec411082a40e20dac64314b106ce0da81b309391a46112815b047608e445081e3003600743484937947e27741af8a40924f278c05d89529243113485642c39242154a160c2c105b60b0c73e42c19d420b047c84921807e00d46b8476f8ede198a485d19b14dd205e5398a6315222a644ae86a126921e948ca44d3902e261a113c4d3044d19de154867691870634396485d94e60dac54d484584ae0bba41fc50910b9133e4a6896312ba133c4a3441f883e1554860482383ba242c40cc21f0091193646388e88b3734cc32a8cbe8b2b2d945c386551701161643a931c842f253c4b0893d042e25722b7c95d12a6258c9a589508abf25744a389630b2a254210bc1af042d0c564a9895d2572258a129c823110d085e10b894c8433249c6af418f8a82154a0b7c18f051e0a1c10c826104be157c46b897b0b0a088424f831504a611342e483c708ce15bc53b898514f228ac5368a5b14de4b840b7837d0b3a43922b7d11f15a20cc45104467a22211644984253a63a20041c188d7043e25ec47983d70b4e302472188f1103615bc1d781d5039a2bec24d8c5904a60ffc30d869314724b9c544431590020bc446b821f04420aec2c280170b6611442158495092623cc18a881b0552021c1fd84e30a062494233455f8432098412f8287051e063c148855f081a4cec70c844d07b218542cbc8850b36257454c8a35150e29cc97085970c99166e409869912a628ac41f8a6c8abf248440c435b89e2) (q (ReplayFast.packedGroup 6 0xc7400b86f707b2032c2cb887b090a10f462740cb8a6e14d41c1865f0f52107202ac28f067a0e0c21d800d063a005c0c0850105420c0415482a7054a0c140798259036611441eb82d501aa032c341802b04020f0c02a88b707ee138a0d9c017063a0034147843b067a0e0c0c082a106020aa415382a5060a03cc12c83030a020a1c18a868307ae169c0d983d90b2e028400b8907099e00ac27183fd01a2126a0d9c0af067a0e0c006831d116e133c1e181b309590c5600b831d001a0a3c21d833d07060604150830105520a9c152830501e614042d085f1050e0aec2d9844d078e17541318467083e126c0cd88d10ade165c18a834b1dca204474a81271fc50d2e1b98968862b479c207866b0cc2360a079c501050e0a3c0248267048620b418a8e4301e610ac47343158b420f1c2ea852510490a861768181851e0cf421d82bb0b66003418e82e504ae097c0c0849308a20f5c24a848708561a0c4c085cf15f60f641aa8cab0d260c544928817223a4d4c259418184be095c172821f051e0cf421d8287001a005c0c088f307ae169c4c088f1069623bc41e83d9063a126c1ff85968303097c172828f067a0bc421d82870576003418e844d0302066c24b932305420f642cb44119cd610546e942a190fa06fc1508b410a8e2c0409385970822382a150c87d0cae2c24018814b0dd21bbc39d87e909be0a842a6908b1f390606147831d264617242ea844d04be095c1728221051e0cf4178843b050e0aec2d9800d063a005c0c086490ede1854281887d037e19ec32b865d006213a4342852f0bae1f1439d82a08cf72d0433d418195f60e0c00b8597110a0f644568181027624942568625124e237434d467b8cf6157232ec65d1fc9175e0d485d68d0b2c240a585430dd21cec26f467b8ee21ddc39d87d50a9a4c2c93b8faa8cd7479c2078f108cc3479c40587730d6e4b447788f0085873f841618ffc8cbf241c62780f903ba4644478465da0523e6c7b18841204d195e6e08dbb0826358a171cdef1c9e0b8c6f0460d83ee220a2bdc57b0f2d173e344831b02c618322e6c3990736402a2e2cc4912e5160624f84a3094a2ca2267c535089a133a2bfcafb22aa1a6c48a457d8d2a195a2bbc85d148d038e1a980e30d0912b649289a286e707dc25687ab0f46204c5098a6a84c704ec292863c801b003413185810009098e0068263051e0012131c00d067e0cf418e826104c600142e6857d0afe15dc2e785c5002e227415d838323f622fc323848b08fe2d14991400da65e00342c083728c870efc554400d801a0a3c13082aa8bdb0f5c036816e8baf38cc6fd8e3720b2381a2d6d0750bad161e83a85ac84ff019413f455986fe15622afc0cd165d009e1cf8026848f19ac123422b859e08aa2a8c1e922bd147e1cd882a88e711cc41844c5859e1972253c017103d11262c6858f0e190fd622583f507830f042c342d185a212ca221c8f912dd0dce1308373000a0bba218cfe117f23ba21b9c00504c206ec2b0851f0cf90b56069804885a307cc49d40a58aa2029460042c98c36178a159c4d50c22469a006c00504c2003414182ab837619f20f2c2ab154a0dcc56641bb83760b440f2884d1cb9079616a82d31cc506ee22189cb1dc60b8472d400d801a098c41e81cf03ca06ec149837f186a07f429186790cf6444c1da848b18020c5c190821512e1079624b800d801a096c16482830ac24a94224400d800a1314130825b05920a0c1bf86ab0af2160c1ca81e50396073487d8561086224b415e8561125a005c244865f001a12b43d787ab21a60acc43d889d0632162c1128c6f101228da159c321094e0acc2c58c6f0bd91316002932e889310c42af8aad10d213121e4c3c908910b2613082c885b325f451c833114550b2600282ef0c8606ec16482bd05b2096c149838501f2080495283b485930014177826311ae0b22321c2010526096c00282ef11ae098c16482d9057a0e1407c81330b5e1fb410a86431902154487d46438cc210ba164c2c9129a190c05d8dd91c46379c0338e148cfb235c47b4643a66227f2320cedb23ce3ec230ec0df14150b6622a87ec85a30b5c16882d91d410b061608f7a8c1716442c98998887710ec19e4189831202b211bc2ad026e08dc27140f381e620543934605958627ec565427f84fe08e217bc2f709aa2d4a2f8c9770be23bec2748ef68b7f13ac783458781e6111a2bdc38105610fd601580f307e9153e33e823c8a3f0a0c4964217842e3a6c7ff82cf1f11133e1df83d6887b073c24d40f1887a03c2262ca29086222944ed44b593b602ec516400d92c2256c4ac8947001a2542255c69d0b7d120e009822288eb1a7c30e44318a3e29fa212c1a910c5102601a803f1ad90dce23c8ace86cb2a6c53c8aa100b22652164cad912ca2b243028ad681930324068802a84f30d744f04217842e3a041708fa6842f0b1c1648ebe842b33fc22a421384262afa0e7c1d7039e06da0d7cc8101c610220afc303060a0d3c32d807e81e3286c1b28a02800b0dcc13180f1092a09e4130800506660aec1c582bb113204340d489df13d625bc0d789ee800b0dcc13c80f1090e057c3578004821b3a9c8418e60800b0984176857b021a057c00b826309520cf48fd82a9000a191c210843107ad061e2c987be81e309e40af81bb06e6096c13082630ac2) (ReplayFast.packedGroup 6 0x80c4c28a6f14f2128c303828525de0b6452d837d0b2618ac93c87bf0fb21ff43cf925323a608742dd861b0af908761d7859306fa128c33a87351146227c40082f10ace158c2b4931d19ee29b439c8cf307624c0c121871f07f21c3c22b8a7084070a444dd869d01060c7440088d7095e020400b802b01160cc44c584a30c0e03be4ca88d7052226ec400828525de0b6448689830b2649e43b1918112f5022e00b88d710020c7404584db099a19da045c8d713e620041ea808b1042184c10e408b91ae0c744f980ef0106200425780810056044c08c83d504ce0884045822911ae099c110864905760874271853b08020fec1e2931d0406302462c90e1136e222430d847b0fc61f9438686b70bbe0b2479a421d879a1492077c083063a200446b84af010200ac4f98113023202ac077825b04390ace15482b2843b10ac2c241118d0219e40f18110834f19e4182857a828f0c8c0a38a0306ba27e20a3c35f06d22b02045c913115a0c6203bc0770c02363a03bc0fd01163c6402880771ebe00d40a38f6d00f61b2438e8abf05e20cec1908f4a828f01dc27c8ecd1ebe3d5414880fd11c637f473981a9034e3d2c0028f6f082a13c45d08c7280ef13e47668e7300ee3d2c1728f711e7e051c3a0811b0fd217847aa8f5f09ea24642a341478062022c78c805101fa1b4403d40779ce6022c78c80fd00ee1b3c376816d057618346fe81471ea9022e7aa8f5f0c1a37f40458f4b043a0aec1698f6d1ce606a430a42d39ce613e4766860d01163d2c6fe8f5f01fa05b4142826123223dbc02584150ce50876306808b1e9639cc0d3c16d05a625fa045cdfd1ebe0a4407e8c5f18ba0c740028f6f082a13c410e82851eda01b46858f690fd61dc43bd80530a120224045877d0db60ea41de80c302ae069c0d48fcc8c2b39cc0b6886689f33d7c7b58615078e3da402984f901fa269a30ac1191b1d053616b814c8c1b04547b5460182323daa10ec2911ee20f546c7828520da0bc41808f3f0bee3b3410e87110e76153473945f789fa446a144c30120da0a2419e44f785b60a7210ec4f70066087416f8f54825f3e7c0978ed90596479a003d0df000e1faa097c2611f22097c7438faf1c2204bc0d48f9f09e212b404682571e8917c625c8775101917a629180ea8973023482b86d70f9e4a2c062836720b90b0616084b915da3a4a2f3c6372351175e1e88fbc8b9f07ec041808114310f261e487268b4f13c42564137820e4e0409b41d984b221920e8c1d903a1165e12b89748b174a443e9905c8b03049c01885090efa1e54224870d178620a41f180e5086915fe6cf8d950caa36820afc5910b262ad209ac15f02690fb61cf83ec804b0a44012431b87d20c6a1edc3db22f115be2f0812510ed15ae0f8860706622ada2adc331133d137e26f86a32199137e54b869d1531133e1bf83831001131e0dd88e88497150412544ad8076215224ecb0311f90c2e14680ea861334745bb8ba484c713bc39e873f0e761f3c26387e30ad614a42fb4105a0a2041208dc2cf21a90446184823a81db07a405d81aa814f242c52740a394ea204c54b406f88a601bc0fd8291019a0a142af90e7107a0a3419e80a705ca0c1413380a304aa125c35740a780de125c03780cd03f60bb410f8a19051a0cf487391130abe0a1418e82910d5e029c148932301da24344b481f3102629e453a883b145503b61619322814f063443c87dd06124aba037c1150bd2044408d806f05ca0c04181830504ce012403f80a7078e03b2037c2850bd20ccc22782ed04ae01bc995831d091208de468849d14c62a1c51a878d152101be1768257023604441428115089e0f1c1768221043e17a4199801700de08dc03f88d106962494161423785221abc00b831d06160c1c4898a5704c6162c492858115f60a4444882370afe2ab463788b4893b204c52d8a2b14da1e34538431b876a0c6a242c1a91c75119e55f8f2e88b3023c0468f6e845f142c11744419aba04bc6cf40d5a35e035221ec7cb0a6110ee9888ef4883f248c32b4255814e196c2ad8254883b15041b943f79162438a076c0ed07ed0ffe167900687ef4ad448243c396820f0c81484ef204d0f0e27384e920550e9e6e782e11aed0e2e75682e120550dce2778573211e42221a5c48112350c5624e841320250b5627889c0858723947fa42af89ea1af211bc2a1125e224488e856914e906ce2da91b2826f179c0d981ef12d501be1a981d703aa41cc1108137046e01ba150ca9714fe15a454d4025804a077e147833e8367179c30689b8830312040cc414f83de1ffa06ac66308b21dba065c1f712f101567268ebd03523ff2012c00d051e01541e783cb0ba2171c29a8537126200940658259029e0354211840d115e24941d3414f84b2171c2e8828f067a0604457814e830302bc1c18017055e0bb427183050aa9053e49885c7051e0cf41c182bb063a005c4568441083a18f41c5834b0add03ce7b2808d1c75032e01280550a6e14d4147833d001a005c498838304ce032c18282ec8197171c2e8841d03be156c31e88bf0c8d009602a85370a6a24c42e385d1079e149c147843b0b66003400b82e504ae0094206849501e6077c49280ca81e70c74300868106aa053c065c2c31eae15047fe402580aa14dc29a89310a4e0a1c147831d004a14dc12f83cb067a))) (q (q (ReplayFast.packedGroup 6 0x3a1473b8343043a1dc439d89c31d8104a600183d104c23af2001c21d0576000c32a8129025a0d1c1a4c4ef0bfa44ac406412d825a0d1e12f821d00060b946eb884104ae3752096cea7068e3aac1728e7f0252087400184ef078e3a8c1cd8509025a08242a090fd251d0d1e1e78ea6825b095c7384129843a0b942f085df1d05015e833873b0bc2183a001c25f00060f4474d40039d2a376c12b8e6f1ae208741728e7d00060d241a3808d09de10545e68bd10fd6040407f808d09de10541cc8541005e178410487fb20c612b42a987710c9e06b422490670df6341486986c10f72202402b85e48007376c6b8821d05ca39f42f08bcd17a20aec20a880d0ee21dec39d86db054600240948003025a472407f81010e0d0d862fe912b10150d766bb8d9f1b9e151c6e04307860e2282116c22d1cc200c46c0434f9c32107c0b6887c8647164c13a4315811a13c41cc85410346067401790630aa61fec3f586970ee203fc8338d050b2617043ef81c90242013c64142c98faa267210dc4f304350b06160840f20520b0420782c91d560c542ef9020862b1f9c38b87d5133a3f92173c16f05250b261608413081e0b2477b42d38582103c20982c984be38e2158c1d5039a0774099830321f60ac2160c2c11c8a158418a42c1a0263fcc75a825f1e0a40ec16e87170faa422c81b40ef802e03ba155c4f12711007e00f82c0834f1a1c155410b8d12069a032c06502150b161ce85cc804f0ecc0134193a296064a127c017049d0b0600883c0835f41cc0d742ab8bd60d3a14dc2db263d096e1c788868493070498241eb83ce07a40f5893e845b00cc01e8d74826f07dc8b68136843b3afc757821d1d8e08b420a8de507a235e41e38eb304920f3c7624249843a3b1c757825f25b6398a116c29b1cc609246bc8eaf043a3b1c27883cf078e1fec7628eb30ee21424029877d077a0eec10e8ec71d5e13c43fd87750f9e1dec3698771006a0e645fa8bf1109e1dfc03d822d0b6e16d430380e103de055c155853f15be096c5ed80950c4e42f2155c21d1d8e3abc1cc8bf11a52095c73c854101290a6e93a8eae800f13ac003421d84c20874731425b84ae39e2128c4150be109261e88ebe843b420c7574211a32205ba063c607018d080e1a18d92831316a42f34171933627ba0a3c001001904d6317829b2411045e01f814b0f7a4262087c15b18062d7c9598b2081d33ecc7fd861b1ffd02ae27a85fc8107020c146826101170bbc155408385220012040c127188d0006185800080d7393c01f865505161ddc3ea85fd0bc2382202dc4851d5900e61f78134800300040458119079a3f1a000c1470116046478f800104c200e404581130102020c02d8de71c06096c00b8e131bf2038c1a182c505ce28fa02dc039011604647bf800104b6022c08c8f4d011604647d98343002e00e40458119193a02040418285051a038c514837d0116044c1488a651452260c52d826b00d607c40b8876b039206842e789e08003022c08981191c36044c08c808b26760f5407e805b000202ac2fc90990ef61b6c0618fb303523a32055c08b0bad016e99d80fd00b63ef201cc3cd0071016e2fc92068073022c08981170232043c040808300b602ac01c825b01d100e602d808b0226046404080830312386c7e9810f022e02ac07e8fcb011e095c76f803913fe199a055c211254602ac495418984b6016e0c483d50232044c0458147052a15841308edf1e3e3f1c70d8fd11e9a13b401c805b011a0afc12487110e2609b43be871d0d6e42bc98183a125a2486c3a684aa8313022c08981192676044c04580fd07aa04640a38fd31e3e3f1c70d8fd11e9a139c102850b0736016c0468541031203043d386d50efa1c34857845b1f9d062601d8fbc828f051c0898081022e4c3c08782852326148426a927d051a49fc106808b010606249ad82670406038c2e782c10c82119430f4203841a04cc10183750769074e7e98e1b1f663f547468b8d1f9d062608c811702260a1493e808323261484040880525de051c087828d24fe022c175820303124cbc346842b26263eca0a3c117050a464c93e927f021e0204041825709b201fc18682e70232045c089828524fa0834041810f24fe02048c984d900fe1d940558251010e0c3412d8257261e01b4223828d01160f5407e88750856173c0a38e131f6a3b6c82581d284070834099830d106a00aa077c68b21f503a67e988531c35022e14680e913160a1407489930c0e128c14889bb0d3a26140418081021e045c0458203044a005c46b8801063a046415982d9232613242908643100a26240779163092e434c4b7876316ad03a60418081021e045c045820306f2089400b88d7052226ec400831d0232087453b869d050a0acc16c91930992190c53680e914de181c0ab87390c5629e424b89e321d625ea10ec33103e22a3c0ab829113761a940418081021e045c0458203044a005c46b8801063a046414282b305b2464c26486431512458c39b90d318961d8c0bc838d13de0d8424b8aa08407080c5338a5b0662260a101c01711ae2004267868b00fe4bbc3b2408b9002235c041831d095e020400b802b25de022c1018aa114ce29dc14889bb0d2e264c0f88361071a1dac3d984b312f5080e041831d1002235c2578081002e00ac04582911376044c08c810f0d3a) (ReplayFast.packedGroup 6 0x28406b819b0a86366a072c6551aba11040d7409981ca0b9409780bf000602647cc41d78caa13bc70382e90b16095c79e40e581ca01ec00c826102e74b5403740e5817e0b94097800300620aec27783ab0ee61adc32a8361097a1dc43be85df00f601ac29785b308aa0f1c2168bc31f4102fe03d82e5025e006413080031f1e3e346ca8f85017e05cc0728509078e3e1a072c5ef1f0a00c47c784ef07561dc41cc80e482e70aec01884ef07561ddc3ea85fb1f1502fe00c82e51b2a04bc1308f8f09de3e3415d81d706c101ee172826100f63e74172812f00f63e640018f8501332e3412f8e0680f7000c172826116820aec03d812716020264054c25f0765026609785df007e04a432a8f8880f70b947d1406b8576000c20680a9013202fc1308b4100f601ac63987770faa1dd43e7834680d70c7415d8003003202a404c80bf04c22d0403d806b05ca05cc0ebc5df1f1505ce172831d0576000c00c80a9013202fc1308b4100f601ac2068f8d18e61dc47c48399078e3e1c28480e597b60ec2035c40d18e61ddc3ea877b0de21dc43c3873b0ee601ac0558cc107d6106c65c40ab8bc202ac32592850d2a1cec2a6860903b605542a381e7023605e40358399009a36d40728173069a1bcc1d48bda809b151c0ed81e70e76046c0bc854d0bc20494104803f073203941a685410e1a01340eb85050b45013602680910d610396304837b02aa0494104803f07321d4c3aa87510e8e1fc40e487c11686470c07285050b6a14f4137859e80f70aec172800304c2006405f809900f63e3c2a38399007e10340548b4118e61dc46678ccb1b6e049439d811b11b6079c0b287770faa1784055928506eb1a54131c17924e21c0c3638803190601340e4407b881a02a413080bf1682000c63987770faa1dec37887710e76026401f801905ca0aec035819f1f5a367c6448263034a0ecc03d842708463c7423483d684c7103463987770faa1dec37887710e7601ac01f8143a10e3eaa05fc25f015202fc0a18fe5000602a40d48e38828702fc0a18099071e195400181a909d2103417282bb1c0e08242f08375083638cc1ce853f078a098c28585090a9a37d471882f10dc50dd600181a91c69050e05f838f0032000c1ba8e251fc202641728f850bc2000c0928209003236ac274841b1fbe0e7429f808f241a3c8c0a1870b0a120f061e38fdc871f09847f3826100b502fe04c80a9081a0064130800305ca0aec1e18375071e36ac7c28fe71fca389410481250bc23f8420d83c71fbe21cc7ee853f011e142405f870a871f000c00c837504c202a41e1809905ca0aec1c78e0707f238ea1c7c00300320dd413082e505760e3c1ae8f9d041204941e0842b202a0e7404783c7201a014c56343c1883640721d0c73b02350e3e001801906ea098405483c301320b9415d8655071e15bc7cd438f8006103404c83c104c202a41e180190caa0b9415d83a108360e3c7ca43c18a7e023c85287d326d50e86001801901322e342008dbe81331034130800305ca04bc209803104be02647f4902b1c7a06a41d040998576000c13080a905ca04bc104812508260f0c12f840d18e61dec3b8878720ce0e64018809919a6402466b8e2f1ffe106c7fb808f06721ac496380bf01ca013c029817b03461bf43c982570f6a34147ae40998576000c172812f024a097c2068099084a393a04cc2bb0006098405482e5025e04941e1825f081a31cc3b890670836116c72b8e4701320f0222dc40d0849112672792bd1eed104e00c82611b9e36e4172812f081a000c12f8d6b006e06a495e82571b25100601884e90caa10342c583fb84ae3d821fcc6550add02661a18099049501ee685877b0da61dc438e850b00a217d455f85bf24d2187403d43f384ae3d721e2c2092145050e09282090e86003c2a6805305e21b8c7ee40bf8de21b6c0a1800f00e602fa1e0c2571c010ece7c781a91c1d0ec612b8f3a8753141493c43a1a57a095c7b3438f90b615bc0188dc11082095c6c6438d8bc2451a1bac03706e902a61e5825f01510dd6018803f1ac502a601280a886e7480c14940a9879e02a208ec1fd036d02a6130842b023a0dfc05484fd0a720e4c210847f09261cb20ebd0e90fee470a08ec4fd2236144c29c83a30a92006413082e504160cf445d81dd02c2075c08e8643128a004c2cb41d789fa446c2898453043e165a054c2e50152075a156c4ef09ea3f9a0ebc25706a502a613081d701520f3c21541d7879e075c27e8261055a135426d88ed088e169429c42ad89fa09840eb820b155223b40128548803303ac1468045010a01741bf83910a36097c4d089c504ae0f3400c826106e6136c156837503320f441f988ec86eb125400c43738032125411080eb051a0114042805d06fe0e4428d825f1342271412b83cd00320984172820b07a210ac554848111da41cc0cc43478caa13bc42f41af8692130c1b94181835200dc09285e1068631040a5406b89ea04942f08bba80330114130800305ca0aec1ea83d1079a03ac1bf825704be0a341c889c51342146c0c08e43078600640c884bf160200240928127095a382a00cc3c300aa006425f81a900d5060630c81af03010abe0008084825b36e46d585471b2904a6157828a8007097c00182611bc6095c1308129000635dc17282bb043a3ab4017828b1d3e)) (q (ReplayFast.packedGroup 6 0x1bc0488e5720663de482283bb040e02340404091a1120b843af877a80df402471682ad1eb60234256406b80060cfa02ac4fd00b614e400188e3079e45bc25490f304160cfc1c984210a2a144c1d183cb008e002c009805500d6125c2ac806f0712124c8f7406f86a216c4721821713f101ae27e85390006238c1e7916f095243cc00884dd0416152419f839308420e8c12b800b002601ac19d925b03aa07741a986430b62101c721845913f212b407884f51ffd01ae08e85231185016e00181de80ab383c2a38e56808f0f3c75e400b8006238c1e780548007011c00180910016098400cc25f00b5000e048800b00d6098404c825f0032014c1cd80910016000c018806f024a082413082bb158e095c079409987964032048c091008e000c00c803100de0aec02bc4f5177d002e03780910bc2011c00182bb0caa02a403780470006024403584fd00ae16cc00583cf07f5002e27783430a82046c39e90570496002c29c85030989015e048804700de0aec04c854100ae02aa04cc2bb000601bc04880470caa178405482570576000c0378047012213bc12f80991bf501ae12f806a816b0e6402989ac80d701bc04885e1008e000c00c8031024a0824035826105760f0c05a80bf03520314813818102963d94374877d01ca40341cd80530a122f0c563870d085a0f9c83a901481cb098480e8003008e06a40488019006201bc092820900d6098415d8181071a052c7b282f10dda269437190151e5e0e7404780510d75031605f81a9024a2c0205fc5e10062049471d8b01075602a40d287710ca21c0c1d040b5808e024432a8261078601bc2f080030576095c04c80a9108237ea04cc655013102ae3e6935c81230244130825f2056000c0238e57035201bc09282bb01560244130825f2056000c0238e57035201bc09282bb079e316443140ab87862c02048c25f04ae011c001801900de098415d80ab079e0f0c1e380911c02395472083430a82142494b8e5081230f1c0188125035202441048f67201e0d0c2a0808d15760e6c02991fe8157098462c804704ae000c00c803100de393c0d48448811305a40b290bc808f022413090091fd213c4001806f024a01ac15d80ab082a103c7ff8e2f1fee011c050811501ae066c58040ab811202ac12f8e2e815702247f480190156401c68587710732000c018806f024a3ffc05a8053078e3fc205acc8307e502ae04483cf1ffd022615d800300de0064055804d016a0aec001806f0032022413080ab009a178409282091fc20ab401883c10736014c284825725e63d4a05acfe5079e3f82055c089003201bc035826100060aec7f385471fce3ff41cc8ccb199e0ab42f081250412066c0d180ab016a02fc32480a8817f00c41e3849b1fde400c23880530fe641fa055c3990bc200c40929089053a1dc43bb81650e761f5408d928506ea17f2044c2610112097c716408980de006400182bb21da0136018804d22ba330a026c4ef0bc200c4094855d2612193c3258771009a1dca03dc03f0732178409284150692203414e81170c9e192c3b8877703ce067439d87d50a9a046c9428155237618243a987550ea21d1c0e487c105fe022429e822a803301bc00c8261000601ec6e78db7015636441a1811b0e821de42ae8dc08157098400c807b1b6e000c172825d1ad206a41ae407b803201ec6dc84ef00de17845b3800305ca0aec18e8dab025a23d42ae81db01521dc43bd87770ee6079c32787950de21f54055852720f230ac6d940a9807e04a2048c415022d01ee001806f024a006417282bb06ee02a46e5807b1ad600dc0d4814b0dda1ddc4068dc280f700645c28b89000601bc09282bb063a01ec15187430f3230ac05f812505461cf482b87410dde150494c824b0292052c0cf809103ce083a03dc06f003201ea05fc25d1b2502a60378003057613bc32a809904be01bc420801904ae356a04cc037035215ba03dc25d040501be00c826100060b9415d806f0afe04bc6cb803f06ee04a2037c06f000600c403d82e5025e3e1412f81d70352381a037c00305ca04bc03d806f05760c7404c80a9079631b4638803109de0eac3b8877d0a4e3e1c02983b92506166425e850d261204a4327864b139902a600182e5025e00c403d84ef07561dc43ca809924da1df415d8655025212f405492831f4102a61e5806e81330b940978003006201ec27783ab0eee1f5404c908b05ca01bc1e78fa2813302640cd82e5025e000c018807b09de0eac3bb87d50ee21e5403582bb1f16049c19b930b08e2130204cc003006201ec037852705ca04bc15d831d01320b94097800300f613bc15d8b01001200c412f812f09de0eac3bd86db1c0a1054062409989de1e041d5877b0de2421c32a912d0252181c92984c30f361fbc310856c80f7098417282bb000604bc00c8d9f1f3a02a401884f507561dec378814280df0b94035801904c2000c15d806f1f5a367c7ce812f09d2202c3b887950ef61bc43bb87d51f5600c40938337210e4c2c238852c80df0b9409780bf0caa01ec035801904c2000c15d80991b3a32147cd803100de03947068415035d03967cd812f0caa13bc023825d1e86107416980a101ae066c2a18fa881330b9409780bf00f601ac00c826100060aec04c8d9701ca04540238d97007e04bc32a84ef04ba361c20e840f1b32) (ReplayFast.packedGroup 6 0x4972137c00524f1090600287ba8437001438241c9800a07220f2c0050d81047e00286fc805300143df400f8f7200160078bd7000a33ec13784a119de41fc3ca87e3211632ca007c00f07a2003c137802922ba0aac137802922ba2f9c2ae87710efa0a6c5bc4029806a00fc5a7400f99d209bc0028d2f001e305c692804108be086c16f8cc0801f003c12f8ba6801f003c13780051a5e3494674803b082a0eb2007c005001e079467d400f879e003c0f28cf4801f079400783d116d9003e014800f0a66302a014c7110efa0edc1e38cdc801f00bc13784ef094a128c1e38cdd07360edc284802900a61e14649873104ae000c6598c5b251e081c2a0808d251631dc28f800f0682176408f82b683cb09bc01d915d000a34f412087710efa0794155c3c71a1107961db829b1a720f4c5bc41bd89ea0a2c8588773097a1f1a002c00d04c20a141468291000a158417781bb052206f424f89b303c90a7e2278a8684df0a7c1378c26853f354c69a83c71a260a7c5c482ad0efa1dc468082ab101a2eda156cd35076e0f4c6a642ab84de4d8214fc26f184e4d7c25284a300a60ee43be8771005e3404120c4f104810a6e25284a300a60ee2137cd0119ae08746a182dd0e221e5423042658b26037c2b18567093e30f489a914d005e1eac869874f21e20c8c397929100a249e436a8095048d01de046808f00ed09760fa925e845707cc0ab86070d3a43bc23791430f5e1eac02987f10f16055c30381f308de2cec34e9243143a21448a185df0a5600c42c09198842329dc4098a98835f07540d7420f8c320472003c0070561082e00383068407001c18d40a5800e02920f5c0071265079e003854e83c3001c43641df800e0ed20eec0070fb904ce003813283af001c2aa41d1800e22fa0d7c0070a3506960038464833f001c2194187800e10ba0c0c007085105ae003842082d3001c1f7415b800e0bca09dc007027501fe003807e829300341334143a1e6004410841418c2e247a096c9c525fd04a614a810a822f0c740b7410f85c2105432a81ae82170bb400182ea81ef000c8bf40f18b4a48e407b406d9d2a3a6c03683d11ae1027e278840f0e521fe2036c09f1d3e13c40858ddb082a1fec3ba87cf0ef61b6c3b887870efa00d45e68bd100da3a6429f808f06722f1c1558adf07e212b4070859102021a5c0bd8629035a1bec37f878b0f461b043dc87db1876456c23592870b8101b604f8e9f09e2042c6ed84150ff61dd43e7877b0db61dc43be906701e2397401a83d9021e399412b8e6f1a0a425c955905d04d2037c2c992810d2e01b413a8e9721a62f0c3e1410f9d36043c1e78e9c821f027c74f84f10216376c20a87fb0ee21c740788e5d23e62afc74482f101e5042e078825f1cb903ce001833a81e303c474e809f1d3e14cc8428e97078e3a6a04fc0f11d3a098472e809f1ae214cc38c877910163a5204fc09f1d3503c61e78e9a81cb0cbc0a040ab86fa061a04cc2c11e21024630d821c80df07ac4a485c480ab13ac8fe400780aa0244003807125aa026407e80ab00e2056c14f838306fe01bc193810e8157133c6524007800e133c05580c5800a02fe148800c81572d7c64d809f8232003204cc15b044a0e141bf82e681230984003406f80a200d4275850b0879001e003816b013e19fc34386630702097c12b8b9d17322ec45da9295172d001e14f8381070a02bc003929f04ae0c24037829f015e0c2401d927518223014612853f04c901be93a8c22800f02bc02a829f168219fc343866307020dfc003806f082a00ec1c2837f01223154634865501320a4c2d983110ae102661c1837f0616225c6284091882a00ec04880fd0232166c8ea40918a82105401d838506fe0a4c2d98552800f02bc133829f00aa2d0433f86870cc6001c048841500760e041bf809918c6352c66386550b16066c4924099882a00ec0ad82250d1e07841bf8ad30b660dca048c0af0cfe1a1c331838106fe01be66681d11249001e5a0815b01fa01bc02880070fc2351a003c03b082a001c6318d4b15d6331a02ac3cf00a901be01d8b5917021654278932480ab4b5402a815b044a0e141bf806f052602061ea816e80df0f548684055815e097c04f40478a3217fa01cc16d053500660058003204e095c00c804704be4e2c7b28e3b0a4617a419a8dc105e20c0401c8f2e808f418412b8f651fce0c74001800b003201bc0408f9d01220d1481590230bbe3ab4093819b040e409c046803717ca015437486eb00961c743ca86d708c602f407e80dd010a37040808047072e28f2042c04501090246815902303363ab47f38ac520c2204c5f283710eb61baa040c06f04ae3d947f38003157901be1c58fe68033000c7568fe720560b847f3801913b9011e178830108cd00e60cd8341005e2afc39287210f061b6482b929120f6103480a85ad203a10b421c8bc32019002e12b803900063f9c1c5902b11c638ec023800b21e600b400a801122de3d94079806f03023e72037cf65040e3f9c1c58dc105ee3cbc0288055a0460e7c0938ac68073011c005800322de00e46db8dcf074e13d489f8dc880730f2c00190f30022005402a82f71e66042c9468399008e002c016801311c613f41058257079e32440358387051e0a0c1c983910a720e8c289842f0a0600e41a08c8101f610b41c487dd081a)))) (q (q (q (ReplayFast.packedGroup 6 0x3e4c54b84df10a2125c3a240f38576039c32480f300be257c54b8baf0f5e1e740fb8a8d0aae2cec50e91d309d24c2c3e492d081e7017c4af8a9701ce124c5d787ad21962a040fb849713da122405d8a93020a05ec0b681aa80bf017c1c380979376028a02fc28d14e900de2c886a324490036041800c803f095c12f83d118b2007c0798fd501ce00dc24a84d2806f08741e880f31faa08fc26f8443006e06a4135401f84be0a341e88c59138a08fc1418045039607f424b801f103619e461a401f808a0abc02e805f07d20f4411f82c701ee000c26681df0406039c0978689092a082400f82f31156290c4aa8a81150a29f447d8a7b1a62025a0e5c1cb05e2097c14683d118b227141e6823f01ee000c265821d113625142168f3904b640ba0e5c3d504be0a341e88c59078601144d089c5047e095c122881b0cf21a0430890c703960d6415b82bb203e08741358fff001331cc3bd86db03524dac0048b0084d70f447274037843a0b1c0388fb91e5638bc7f48f5d0a8213c41cc8415006e0814406863f0d66154c3b8877b0eea419c36d87cf1a0a4aac2b9826d04d644d414d82f50a1e1ab457242c787a2410a0d2c6ab0cf2069428c8065079e0f2c22382c7067e235c99d81bb11d2099c246842a858f1aac156c86105dd08461b7821084e715042b64265865e039a124c39301d5090648887a5215108c6404920104e5084634c82492469082e2258444838b1fc412041b98f3e1b9423681c50372041a0f6c1ed1f1a0b8409741ed858e0ffa0edc61b1e1d07561b78826839b19e416e41af839a06ba0d9c1d50415010624e81da8067010401941898af2062200fc01d003d035600b80d4832716dc0d94183907219643ec80af21a646f4133412b962e4612073ca99004300840738aa113de04ac533818303262a740f6828d12c107b6315817906ce19a48a984b1229a02bc2b08a4b0eae1eac12182ac83270a3c0c1ca770042039c55091bf13dd04ae01080e7154227bc09591bf14ed04ae0958a3911962324146896100de0a3c54e412b81ce0084141830681cf00844f78183032629dc073824d1026447c1b48a4b26562002073c1930256039c149419381ce25840c1812b153a232c464828300de28e2073c28d14ee04ac01089ef03da060c0fc80e7032507e6146831d11ae20040e1d2cd0c261844239418394ce060c2498a82830704ac54e818314ee0a344b0802113de4e441754183804227bc1af911e825700844f7829112c20a3c53b86a70386299c1af8313230100860cd88cb1192125c550869904222a74010828d0506258451c81f706fa037c2c992931506123c54a9093187a44d44da93790f56056401784e704ca434c3d18a6721e20c8c0c18633011a12e402881e502561ae2010c497154229dc010821103f20a4c53b84971026447c57c812d100107e653b81f904222a7424b8aa1050a28e42c99293092a2a0a108c29112c207dc24b8aa121261eac869828f14ee08441438813223e28e457c836b01be292c400901b054a0894118938a804300845254211863a0a3c108430793de29dc55091bf15310bae1418a38855b1d3c1338d0f00060a54175402788ae009a096c18b054a203a089c113025902960528bc904cd098e29a891683b72c0c6f580371cbd068e284805482d713f40b58538801f003c386404d859e0132080c1010559046e2f0803b07320b3c09280a90aba151c0ae81db0ee2068c34a81650e76098c08d42bd815e06da154c10b067d084e109880a8437086c39a8272847f0004885420d8552042a071c5690b72186c2c4406f82b24532007c6030c4e17bc34a800f217101262ba851900d208fc18682eb060e4644142828318360af40ea8527149601bc1ea804880df08342ba8069057a306c8c88283050a146411f8161061a0bac1838a4b00de00341e7933b135d01be29380c901c6190403783088093012403783530c820c263028a1d12510af628c8069047e0c342ba82bd060f01a427e84dc85ff0b0476142b98082102201ec03f007a35fa099c2ef021604cc18182b885ef000c87942f3932a26442b4898685db378475384151d7909c699d8e1b1e9a3f4c7de808d0b4d09467458e8d079e3a3c27582711bb2094474881471ade202c3bd871b04c2414c72d425184a23764138c25f04e109f613e8ee684e3420c72d4251882a00ec93a8e5b04c2097c12b8e911d12376473684f104a108f60f28d3a82bb17841679308817f097c41e80bf01020c740ae816f0ec20c620aec23d04be02fc143831d02ba02041488017092e442c18788d704420aa42d082710baa04ec245849512424d1498e834f121a0b0a138c31d0bd908f618e815d05d6235a078c6a70d3224d2040c31d0102174418e8271186a200428c8287047a006c2e9898101e2171c2e580170a6e23ac400831d119a0bac187813b03ae16c499e4271851e235a118c24304e10306288823080ef03f403b80c0820b04145d742e98d420972173c5c9027500ce0198d728093034402442e593ba2894524939105bf2534146867c84f324dc13c89e306c6296a13cc36904f1078e0f1823c85bb0c3c290823f003a067a055c0df026d001600280aa811300140444263800a098a169c005062901ee002807a829f00140a741b3800a06ca158c00521d10ab600286f8855700142d1429b800a) (ReplayFast.packedGroup 6 0x14d4040800b05ee015c01684150aa614ec2e385d1051e05a2040c28707aa050c12b84fd0a6a0a1c1ea8931002e05bc83682b304c60a3c00680e3036a0204492819081f705c44b740a5a136029438b84c3059103067278de1030238d407d8de1018a438406091391c9103ee7278e491c36378416d8e3509ea44e4060cde1030a38d40c68d6702da386c001833f06760bc472781971c122cd41818df70426392c87983cb000238fc2ae87710efa1c7444380c1085a09a407d839107260a3c0d3816a832f38d47278d6702da386c0c2800306760bc401f854d0e821de4145418d830a38d41ea823f079a392c6fb8e3f031a386c001833b05e2145a0c6d20f01cd06166f78e3505c6479a0c0c2e11c5105ce05d91e882bf06cc12a807e82330df410d40cf82a2054c35f40a58caa033a041cb3924ea3c2c76f8eff0c36068a000c083014a0004010825f022a360207ec0571e1a3ba4787843b09fd020e052802100ae097c04193630796420c01080fd1d92339c7854083814a097c0418021022b420c02b40838042020c02b90e101fa3bfc029913081873ba47868ecf1e1e02f632a8272814b008400080a5045a020c07e805707ee02f484c877b0db604546f78e61018606a477441158042029405e8101a4ea015a05ec02100ae020c31c82ed00ce3162034c057267601a2052c02100ae008412b8083014a0bb408040a58042020c870825701fa00fc05e8c730ef61b6c08c811518e61dd43e7877b0db600fc01080fd014a4aac2a090a51c9d02f60108083121e057c05e8e4d02e61ddc3ea8e4f211639220b9c03f21c20eaa05ec083004200fc87080fd0352023405e86db11a9057e7ba84151bfd046601080fd1c9a4aac7ba41159eae3b546ff41018002020c01080fd1d7a378473a82d51ae9038e0c08250814b00fc639877b0db64aac714402188a60294146808300420a4464888d711ee221407381f91fb50296146802111ae113c24980830042029483a86230912100c20284cb090502961468021067e020c0d5828d11a101de19590f880930b945234021879e0084062811902e50086010864903fe0bbc041844f08a601241e783c3022a0a1412b80770b0e08dc244802080ef046407e8e1900ee3d447108da713823f0a03bc119264e15cc3e886d90ef2029470a8da5005e01da052c80d0ff6357a024c0210106114c22782ef014a07fc57d825f00920f3c14889bb12f643bc3d5878b01c60404082c1bf0c36039a080c3d9050a039c101820881c743bc3d5878b032a0f6414289b5036e080c0af40cd8b061402010c0a5019a04040c28021031a0a344f1810503f626148b287ab0f462bec227845314da23442c8938f01c629c40cb892483f700844c2889f114603f41158a6e820b26140828a4e831b0a3453c4185870e0d940668021014a06141b6805912dd06160668021014a441c8d0896e819b0a3453980a5020225ec57d8291019a45a422982a0819b164414f40a584b60874066855f051a029424b932f121a103408c8245069d029612d840d079e0464066881903f6286402590e7031a20f407e80c5000602940ca841f24aa061212dc495043a157c146849713b10876146821d092a238210ec21d081a03341618245889e237a10ec0c5265d08264c491cf05b1080e198917283f34c8c02f856910920a820cac2c11ca505a627181690551046e18083910726065202bc057001a4072080c29100bd015e753901f2032015c77a87e70e2e1f548458fe080af097c1308e35203a3f84753901f171a406200cc02f018a0c7469580191eea410475e9043040e02340808f37166a3e941678057023504062ae87730d6e1dc438e8399005e01442fa82130bc61f8435880df020101ee167807a83cf3d246fc84151ea106460368fe11ffa243c65e8db11eae38a4169819083bf3c9c6fb8f371cd23cd45c68f388397006c00982ae836f182c4da41ab9c32045446341a581f20f220c0c2711c3606a47d940cf89e61c52034d2751dbd011e2c88046807b00f472f406581c204da024c1ff2639011e34e85c080470a3c98e401d89fa0074177801d019e4284085401d8046019400e4023899a033c24b804700460ada023c4fd019e13340dd84fb235e08a40d28497008e0a1413b826700924d5c18f8c33081a109c4d7406589f60a1426680cf235e08a40d28065092e0802032c57509fa13ec13b8267019e1464032849700d2008e249802280d3060495b807e803b133406784fb235e08a40d2919120da007403482b7067e0c5a0d2c519092e0a0c2ac919120da079c00e806907224852024c31711ae0122011c4fd09f60054011801d2322306c14280d704cd033e27e84fb099a132c28c84970c762d240d591af00ca0f3c0d2825906aa0f2c2238ef3036e0a1414481f9019e41b40e188c7098d06de31d83551692124c61982ad16a606ec46b864c834b13f40d241ab8c76129a097c609065211d2079c6650cda170202ac50b00a9028e1c88200812f204c4f5405f93222a5c0798a9f0146025c073805f12be2314460926114921ad4532810314aa0416094924e814726444f680e7020a29d419880a2820b2a5c0798a9f0d32017c4af81fd132204145328379050628dc06f9233015e06dc0ba90811519041602f8a9701e62a7c34c895f0506148c51b80af26fd03ce4c88a8d01e6)) (q (ReplayFast.packedGroup 6 0x44047800d0dee0652008c11f0021006e05581a30176025a008c011001a41d404782668023016c008840503960044143899702dd004683a801902de0a3c64082870036004405f8023032e03ec05d848900c9006e11d82270471004683a8c81051e004400d848b2625006e05e8fb08023006403c808f20ea00341438c8102de4cec46c8e1f03ce26042ea919703b6078c0e680110036101c29d84cb04460aec0658fc31c2a3df43298fbe8197023c00685f901e2105470b8e1d0196380a078cfc91fae3e04065c509175102f6047800d0b663d1c7098fb711b20d6a055c1451026044a047c019011d02960cf8333030d023e08f808f051e0c740578287014a204c0658144814b29cc0ec8112811f02941478287011e02bc08f8065832e25ec078813700ca02ac0bb8aaa814b097c12c8033001a16cc0dd81f9014a3b8c76e8ecb017a3b6a052c5b323ce3f140528fb083f33f0c8f38ee083b32acc057808f05d22cc412e417781c2037c90e8ab300b22662050c0a101ad04d63c7817080cf019c0068da680cf019c09a825f00cf35ec6d48da500ce094209ac2571b12357c6d2803b09e2158410c880d0eea12e401040958b26037c1be81f721de44d423c8ce303b21eac3db807300ea434c87888090a8202340678095026a20da067c2b103ca2afc0678724826b037c0bc8177046100be2a0808d005e01f40bf86c90d9a419c38684b9026a092a005c451001507b6195881283d312d40b4417383d205ca066c221019907ae0058170834b16bc0d241cd8d12073205ac2c71b9d00d601a80b483b7175417341d9a6de4e020e3c23502e104ce1e683d1247101fe099807e838b45943d787470252468a072c6950c0e0714072411f889a002a064c0911d75026604c8f0a81230244128409983b63b7a01ec37d01be047a019c2b9006600f2000c001013101960008064814700040514017802e03220a4c001029102ae00080aa835f00040d74085800202120dfc00106e504de0008136836f00040ec41b5800208520d9c00105a106ae00b83f4834f00040f541a38002249a0cbc0010f41064600089a0831f005c40e418d800230ca0c2c001242506060008b5c81af000406b417180020a4a0b6c001040100ae00b802a82d700044ac41698002252a0afc00112a90576000894e829b00044a341458002254a0a1c00112a1045e00b84e2822b00044b6411380022572088c0011279038e00089628187000422a407b8002256a02ac0df047900866d5811301c635f46dc806d00f604446b080c51b6e105401d80c3004205746ca8b3500aa361203dc1111ac2044c0628db7101a1dc43ca8779082a00ec1cc80c3004201b46dc8db320fe177c238807b1b16063c2948bda80f7044c0628db7063a038c6be80c3004213ac1cc81111ac236c45b1824300f6365459a8d85040a142c384853f1b5e106c5e44113818600846d181130c3636e2089c0e31afa04446b080c3004236c41308db7101a1dcc35b8c2f078e36b2088c25f1afa36ac071c06d00ce36e2061c3cf1b610266062826704ee0444149833307220e4c13f851d02bd023e03c8493011e125c089408f84be0a3c0068ef9022a02640058033057e1c643688291015e1aa4143892108a2023c0738497078e0b14057800d0522030c071895d156629cc17f82c105d2373423b9030822b002c07384510d5200344908287092e02bc83a834b21f60a3c06188fe8133003477c8291015e1aa414389210016114404780e7092e0f1c162809901c70a442d980c3150e27ac4ae8a35117203842ce888d020e1b8436e874721a61e2c8b18cf30f6a10d411292ed0a160f740b787c50e1a0c74833877d0e3a41ec85793030532486a061c2910196071c4ab894b0f560a3c869895322c6204c1128116811f29fc0658954810f0cb407340798ba6002a028d341183d003e2b1800e809b17ec81f403987b20902010c04d00723ed4062900500423f9420a8142809b01b47f280e3200d00e601c802180da401c0109000807301b477582d700722fe47f24039809a3f940368ffb082a38ac12f8eeb07a240040a68db4804300e40108db507a23fea026c00d200900e627a8fe48043030c01080791fca049c20a9005018a00e47da402180423f940188127073e05b47da80c50006030c802880d0ee21e5483f8471009a0cec19f8f8d060a0e4c59a8f29040a01443588087011e07747f940219fca00c4093839f081a42243b8816900f2030c010807319060452010cfb5018a4014001840d21121dc43ca926d0eee1f5401081450c7e04520a2c13f0bf6181c68f896680f3049c7f281691f6a42243b8877b0da61bc4018839f053a05140f68b351e52081402886b100f202c4061416982da13da010c0211ff5050e93a8eea822b095c7ac40e38186019c77540c384be38aa00cc3d10017045400c800b04b200342d98057266a030a005c25f001500660718019021f479c02b40e3801604c200cc057001a002c2d980c11e1a3c3c31c880d0eea1f3c84a8ee8801700342d980c10016006402b803b21c2105440687750f9e425c12b80570aa612ec4278f7280330064005800d1fa622040734019851e03ac006800b01c6371c12b80190181038e0608057082a00ec2d980e28017149c00540e384ae063c040ce751eee043c7ab400b89fa005c00685b30182) (ReplayFast.packedGroup 6 0x1e8c8ca83d90c6605e43d88ae30f5a432c3d7879d01ce1a740b98bfb002203b41f08a6d00620374093907102fe0ebc484400b80be05148a687b10fb62b8c3d690cb01ce1a7444f88a3009a01bc6408a2b14e2007c0bd800b14d605cc5fd801101da29b406e80db004220bc1ec8048804300c4316863101e614ac38787090d961afc09c807c8017017c0a280e7009a007c6408a71229a1ec43ed889f11461034005866d0c5218b431880f3027a4de2005c05f028a039c0268c8114e2228c44f806f145645343d887db15c607dc34e882f14020f641058a6d01c2164421b804724b20f941f1852b016e009c5374001801a017c0a281f701ce1a7444f88a3003209a40288a5b049a002c538914d0f561eb4865804f13c612dc0bd8c31016e02c4000802100aa19bc6658c53105e027c657404f80be05140288a5b001629c400c81f723c229e4923804e80a3017c073869d028a01444f1817906f207dc44f88a3229a448433487ab016e02c402a80578002008202ac0ff03ca0594090885680a305140fb805f009e43bc3d687d719da125c53c404f892a29aa026c243028a017c12684d11455012e24a89e2809316bc07c8cff0e4d01161328028808706ec1778028808348a43d5874f0962343c0948028807f03d400b81ce807b017c514923714b900a616f8029007a2932014c03f1496017c0148a47112a224c4bf916502b2025451f80490d8a1244522403f8052289201ec029144a291c0fb805f0b264a4c44a8893012a25fa01dc37d229a338c3d787ab03261fc482d4029948e017c8a687b70eda0a0c52088d70a89008e3a5860906f645343d687d70f5e1fc43a386f50f561a8c19491a325e2451409791c30bc2049403a852b0bea1c9439186ef0faa1cfc0a585fd0546064c9b8401f8a52163c66d4011817648ca007d2492346156c28582f88013019c000c3d100ae051c0008009081a0f341ea807121c20e9407387770eea1f54064803d007e020c12f8257018203a425c80808003002420683cd07a20f5418e80c501d6072c0c883910002097c11f80f700060214022842b0506139426584cd02b612042058175085a06ac344804b032201c402b80c1007642643b8877d0e3a003c8bb8217147a0b7c512897f06f605540f78054801f0ad40ef82f1110e08bc8164001801210341e683d107aa0004080800e8003072c12480eb018a002420683cd07a20bec030887104fa04ec2d88133088e046c000922305962774218810d0352008a007c0c5001e3be4206842b07b2010402b8ee91d923c3477f80c121321dc43ba877d0e3a12e40288886801300a41e683d10182051c00480eb0022390c00f820f050607a200fc02907a2004402b80c1082a017c0388593191e039c02f859300ae105425587df0dca263c089818513550046004805f01d60f4402b8399130e229c0af8283145a025453f4009828e00a41e880c100ae00240f58269003e3f4c406877120ce004200fc3d1001200a41ea80e7263a051c0608057082a2202008cd051e9a095c034400987a200a41e683d500ae051c87080c100760eac3bb87d500221dc40e9885905de2114004823f003e3aec75e8e751d7222241f6400980e2015c870803b07561ddc3ea803d0ee20aec1778845001208fc7fd801f010220fc1f68ff8807b3f4c05a903f11020b6c2fd4011828e030402b84152676004462c8881009900a602181af0086072c03180d700ba0782007c057007a3984787855d0eee1f543b8877d07320f5478584e900be305405780990d3a14a430d8617018a0bec78685011d9216d4102800f026202a4985806304920f342ee804b01aa3bfc01483bd0372038a01ece611e1e15743bb87d507aa3c2c01e8f0d026211ec32a8ee8807b4cd406287ed037900be35191890f621f6c57187ab0e9e434c3db817b03ee0df42c9939101be00f419190f12706191493d89c9009e142c04680b709ce033c017408b8662055c2b59253139e0b3201cd1bf150e112c0f585c3088a00e4548400b801604d203fc00b038d000600580008093002c024405f8016017a00fc00b003d01e600585f680cb002c0df405b801606da019c00b036900b600584de804b002c1504019801605c200ac00b0d5d004e00580c28023316417682db2675001e005825f001a001c0098015005a010c06980d10452122400c803305760094355816d067a0ab459e91fb033201fc00891d72182436421f854907ad009600691af02160aec12f81dd0cc618ec31a80a52636004612c800b001a097c0b8828100220092019c019000e0054006825f067e1aac01991af05962d240c34033815e006419f828300450066057825f05de022c14181bb0045001e00384970926035c04d8259031a03bc0c080a1001a46bc114801900660c8446b86ab072a061c95d40338016003412f81b5118e2cda00cc8cd000f125c249825904be001c00584970926035c04d80a100320964006825f235e0b2c0da8033004b043c07e40238016017c51282df187a291a003c0d7013a026c0c680ef001a028c0d38007060601fc19e91af0d56074200cc493092e063415740118016109c061400b801600941478011263a0044535881300320044535811f02de089458d8115164607d4361876321a60a1c8b18ab080230044011808f001a3862011c0110046023c00681048047))) (q (q (ReplayFast.packedGroup 6 0x39a00ec05f030a22f4314800501be164c1be88b90d2e154405880b700ae007437d87d90ffa06b42e0927b21ea423404485070ac6185c2ed920a803b037c2c9837d21a61e8c0f290f108fa05442a58230800b037c2c9837d0d2e0d9c00281090dba1b7c869874f04de07943eb827502a600b200dc0df06fa22f40c2805f003a298c45a800502121b7400d81e4800b0d9c06f859306fa1a5c039801f0e6e1d54401800504ea00b68468246803f1c040e481650125007606f805f0b260614640824300360462007c0df002a061402f817b02f22a445318c81001e1cdc3728107033a0684036401b82ae2a2a00cc2830001004602f8041005648a43d887db15c61eac86986970b26338c322938301be43c493d827509ce142c945872b0e3e1adc55f85310652182401d400b8002017c0058a7f02be229c455922900820a0c00e803c8017017c34b8569000200540c2800b00be044c141883b0041002e8c3802a8013060c0104001802a00040f8800300be002400c80111536044c45e88b913d624441b687670ed61da43ce86e50f221f6c073803909ae3c4c61d909d0016158c2b380b1016e1424029808b151500460008011000207c402f92dd0ed61ecc000805f03e21a942594019892a0022007c243049a43c40104009802a00040f88009001e004619880e6801f017c87787b70eda4b740004009801200a400a800103e2000c02f802514fe2a6c0898c87003204ac4f58969031604b41268353064a294c14a91690a8a055433882fc8013005400081f10006017c15d8009004a2a6c2bb812a801307b40004003802a124c00180290012000424b832b26460004195805f0d4a4ccc0d880770176044a004c01500060114073849700521224004813f13d2279c09f89eb22ca1eac3a78185001a155c27082e1169226c2004c497001a01b45a4801500060114073802d005200241b189eb10a2279a004ca5f1a5a298a003c00714fd000e24b800f01ce00b42498015030a017c0019165038a1eac3d887b715c60a0c0108593000e00240a6815d0206050c244807b018e05aa004c05f0b260df486984d101be4e0c6718809040e0234008913501722afc43780730e4a01bc06786bf02fa2782003c8ab003d000e4f580070226124c53f80bb001e00540c2800d00be0a0c01080df020e1b7436f90d3219643c4121814900062d24531817901da053c0b381650011003e24b80010926005402f80e711a20cc400d8009005e044c45e89eb25be01cc03a80bb05d223fc3b3876b0382037c06d81c30e8e1c04076800f14a500be02c80008037124c4688015092e0cf400080e70662006402c801b11fe18ec152880680570a0c010402380be0534437886b0129005600a8283004500760ac8020802b00ac000898f10260c7400a880111ae25bc1b6835f003a2652015c001223e263a011c021131e008c425884700be0444244898d005e125c4b7402380be263c01089950222212c423802312de48a402081591305008e02f898f004600842c98995252612544c3402784be148a011c1f703e60442010ca35003205a401089db01ce008c0148027147617cc1089151145a121c519402792fa00844ed80230052039c2b2849303d1008e01089db001a017c3518169004628ec00386ab0912124c5198a2d03d246bc33180110182189406c882f07b200ca011c2bb01ce00844ed816900be01045148103144e008c4be402192fa039c8b287af0fe200840228027092e28ea013c02901ce4a74518402182d2017c4be80e722ca1eb43eb800d03ee222c4478497092a071451d8a2d144e4a4c2b483330cda16342c785bd123e28148aa861b0bde28c446680911c421c3459d86e917c9007e02f88a702be0254516401d8386260a00bc28314750056000808700520c7424b88010026005400c8017063212bc344803f00ca010a00bc0190026003413d827700fe005c187810a802f08cc8ed8317054e005c22e821f0056063c056822103ae045a009c16102c6005c41e400b8b22417a000ca7300be05148a687ab0f161e8c00089e3001600648f08a5b093229ac2488a71232a0f6c1ec804914d9002e0a2805f00260f6401b8a6d14f2002c8a687b10fb61eb43c4800d01ce007453585691072106420b8ebd145602bc21c8eb104a6104422e807900d60244761401394f2004c538805f028a45343d887db0f561e2c00e8a6b07b620e4536804914550076000804a8027000424589e28017261400089e3092a039c009805f028a45343d7879d00162422009c001092e278a005c3af14d6002c073800113c6017c0a2914d0f621f6c3d687d70f121eac3d1889f14f215a441c8a2b20e20f6420c84170166122c5388629231628140e08123006a44d2005c00113c6017c0a2914d0f561e2c0fb80e70d3a29b42c8849514d6004c1ed81eb14e21e3c2488a5b14f209bc3158569028216e2000c0010336002c492802100be05148a687b115c600740b98a6c803b002c02f8145229a4e44515819b0346007c538800104f224943d7879d01ce009c1fe801d149e07144c2401d8b5e03e410680310b56030408b80cd003a016a018c20d01f210e41e780cd022e08d41274027831241c40d283af077e0334053820d022d007e00580010336249400f8021892629aa00fc89f00be0514451802f1456002c52d914d0f56) (ReplayFast.packedGroup 3 0x2453f400f892a0094529805f0d2e042c14a91a30e921f6c93d802a801700540018001153600144f8800f01c6017c8a687ab21a61edc46788d3030a002c5348379003200842c980df187a19148788809136a023403a80ce801f017c071802b02ea30f4057811c801701bc015400580060014071805f153600040058a852722005a005c003000a2a6c071805f119e234c00a8001081a025400b4005802a00040058005022648a402087ad0286432c007802903aa121c03d400f820605740e280e6800b017c34b819b002a06140008003002222f400c80210b26037c007801b152218a40028a63003a0d5c0818a530556)) (q (ReplayFast.packedGroup 2 0xe000800513d6002c001801501ce00240068283116a044c02f86970042003c24a833307be0094009867923b21cca007c05f0042164c531837900520394545400d83fa044c02f8697030a062c24a8283004a008415e86e6801300540018001001600144f580e702260614006805f001e0a5c1418495004e) (ReplayFast.packedGroup 1 0x17c00a81850016000c00080190042164c9498495000d0006001801500020014005805f0d2e06cc3d887db0506017c01088390045))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26575 : (runProg 6 (evenMask 217) (s26575,get4 s26575 0) p26575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6305 := (m.poolC false [20, 29] [30] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h84 h86 h88 h94 h100 h106 h108 h110
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26575 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R (R Z7720 u94 94) u105 105),(R u1 Z4 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z5127,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1913,Z6182,Z1913,Z1913⟩,⟨Z3018,(R Z6945 u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u100 Z174 100),(R Z4168 u107 107),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1181,(R (R Z5282 u20 20) u84 84),Z1181,Z1181⟩,⟨(R u110 Z2330 110),(R Z6426 u105 105),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3253 127),(R (R Z7100 u40 40) u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z364,(R Z4498 u112 112),Z364,Z364⟩,⟨Z1369,Z5722,Z1369,Z1369⟩,⟨(R (R Z2593 u98 98) u122 122),(R (R Z6567 u98 98) u122 122),(R (R Z2593 u98 98) u122 122),(R (R Z2593 u98 98) u122 122)⟩,⟨Z3456,Z7263,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6022,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u86 Z2795 86),(R Z6757 u40 40),(R u86 Z2795 86),(R u86 Z2795 86)⟩,⟨Z3647,Z7576,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3950 u107 107),(R (R Z7756 u98 98) u105 105),(R u65 Z27 65)⟩,⟨(R u86 Z908 86),Z5191,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u110 Z1958 110),Z6224,(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R Z3096 u44 44),Z6980,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4210 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1259,(R (R (R Z5312 u20 20) u84 84) u124 124),Z1259,Z1259⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6470 u105 105),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),(R (R (R Z7127 u74 74) u94 94) u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4636 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1397,(R Z5807 u112 112),Z1397,Z1397⟩,⟨(R u113 Z2635 113),(R Z6628 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3501,Z7341,Z3501,Z3501⟩⟩,⟨⟨Z679,(R Z4970 u76 76),Z679,Z679⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6062 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2834 127),(R Z6817 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3724,(R Z7599 u105 105),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4040,(R Z7830 u40 40),(R u1 Z45 1)⟩,⟨Z969,(R (R Z5224 u20 20) u84 84),Z969,Z969⟩,⟨Z2024,(R Z6270 u105 105),Z2024,Z2024⟩,⟨(R u127 Z3164 127),(R Z7008 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4241 u20 20) u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1291,Z5523,Z1291,Z1291⟩,⟨(R u49 Z2517 49),(R (R Z6507 u40 40) u94 94),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3327,(R (R Z7161 u74 74) u105 105),Z3327,Z3327⟩⟩,⟨⟨Z473,(R Z4742 u76 76),Z473,Z473⟩,⟨Z1447,(R Z5915 u98 98),Z1447,Z1447⟩,⟨(R u49 Z2707 49),(R (R Z6670 u105 105) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3560,(R Z7416 u40 40),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5023 u76 76) u107 107),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1798 100),(R Z6108 u74 74),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6846 u98 98),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3773,(R Z7649 u98 98),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4104 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R (R Z5253 u20 20) u84 84),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R Z2105 u42 42),(R Z6328 u105 105),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u110 Z3217 110),(R (R Z7046 u40 40) u74 74),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4348 u107 107),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1307,(R Z5602 u107 107),Z1307,Z1307⟩,⟨(R u113 Z2537 113),(R Z6537 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3394,Z7236,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4782 u20 20) u84 84) u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1504,Z5984,Z1504,Z1504⟩,⟨Z2753,(R Z6720 u94 94),Z2753,Z2753⟩,⟨Z3613,(R (R Z7446 u40 40) u98 98),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5061 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1880,(R (R Z6142 u40 40) u74 74),Z1880,Z1880⟩,⟨(R u49 Z2921 49),(R (R Z6894 u40 40) u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3832,(R (R (R Z7690 u40 40) u94 94) u98 98),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R (R Z7732 u94 94) u122 122),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5136 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1922,(R Z6194 u98 98),Z1922,Z1922⟩,⟨(R u63 Z3025 63),(R Z6964 u40 40),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z195 1),Z4186,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1216 88),(R (R (R Z5290 u20 20) u84 84) u124 124),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u110 (R u106 Z2380 106) 110),Z6443,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3257 127),(R (R Z7107 u74 74) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4530 u107 107),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1376,Z5731,Z1376,Z1376⟩,⟨(R u49 Z2597 49),(R Z6579 u105 105),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3463,(R (R Z7272 u40 40) u105 105),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1627 u24 24),(R Z6027 u122 122),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2800,Z6781,Z2800,Z2800⟩,⟨Z3672,(R (R Z7581 u40 40) u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3978,(R (R Z7767 u98 98) u122 122),(R u65 Z32 65)⟩,⟨Z935,(R (R Z5210 u20 20) u84 84),Z935,Z935⟩,⟨Z1966,(R Z6232 u122 122),Z1966,Z1966⟩,⟨(R u63 Z3127 63),(R (R Z6985 u40 40) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4218 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1265,Z5430,Z1265,Z1265⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6486,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),(R (R (R Z7131 u74 74) u98 98) u105 105),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4688 u107 107) u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1404,(R (R Z5824 u107 107) u112 112),Z1404,Z1404⟩,⟨Z2652,(R Z6644 u40 40),Z2652,Z2652⟩,⟨Z3517,(R Z7350 u94 94),Z3517,Z3517⟩⟩,⟨⟨Z688,(R Z4982 u76 76),Z688,Z688⟩,⟨(R Z1735 u36 36),(R Z6078 u105 105),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u127 Z2847 127),(R Z6828 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3756,(R Z7620 u105 105),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R (R Z4054 u20 20) u76 76) u84 84),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R Z1046 u22 22),(R (R Z5232 u20 20) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2029,Z6288,Z2029,Z2029⟩,⟨Z3177,(R (R Z7016 u40 40) u105 105),Z3177,Z3177⟩⟩,⟨⟨(R u86 Z281 86),(R (R (R Z4245 u20 20) u84 84) u124 124),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1295,Z5533,Z1295,Z1295⟩,⟨(R u113 Z2525 113),(R Z6524 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,(R Z7181 u40 40),Z3351,Z3351⟩⟩,⟨⟨(R Z483 u42 42),Z4757,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1465,(R Z5951 u122 122),Z1465,Z1465⟩,⟨(R u49 Z2718 49),Z6704,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3577,(R Z7424 u98 98),Z3577,Z3577⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5030 u76 76) u107 107),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1850 100),(R Z6122 u74 74),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u88 Z2895 88),(R Z6872 u105 105),(R u88 Z2895 88),(R u88 Z2895 88)⟩,⟨Z3797,Z7658,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4116 u76 76) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1129,(R (R Z5257 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2204,(R Z6346 u122 122),Z2204,Z2204⟩,⟨(R u63 Z3234 63),(R (R Z7061 u40 40) u74 74),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4392,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5655,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u49 Z2543 49),(R (R Z6543 u40 40) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3412,(R (R Z7241 u40 40) u94 94),Z3412,Z3412⟩⟩,⟨⟨Z576,Z4850,Z576,Z576⟩,⟨Z1512,(R Z5988 u94 94),Z1512,Z1512⟩,⟨Z2767,Z6729,Z2767,Z2767⟩,⟨Z3617,Z7453,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5068 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1891,(R (R Z6148 u74 74) u105 105),Z1891,Z1891⟩,⟨(R u113 Z2953 113),(R Z6906 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3848,(R (R (R Z7696 u94 94) u98 98) u122 122),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R (R Z7741 u40 40) u98 98),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5144 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1931,Z6202,Z1931,Z1931⟩,⟨(R u127 Z3057 127),(R Z6970 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4196 u20 20) u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R (R Z5303 u20 20) u84 84) u112 112),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u110 Z2384 110),(R Z6454 u98 98),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3263 127),(R Z7116 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u88 Z389 88),Z4550,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1383,(R Z5747 u112 112),Z1383,Z1383⟩,⟨(R u49 Z2610 49),Z6596,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,Z7290,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 Z1649 88),Z6034,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u63 Z2814 63),Z6791,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3686,(R (R Z7587 u94 94) u122 122),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3992,Z7794,(R u1 Z37 1)⟩,⟨Z943,(R (R (R Z5216 u20 20) u84 84) u107 107),Z943,Z943⟩,⟨Z1990,Z6248,Z1990,Z1990⟩,⟨(R u63 Z3138 63),(R Z6992 u98 98),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z249,(R (R (R Z4230 u20 20) u84 84) u107 107),Z249,Z249⟩,⟨Z1282,(R Z5477 u112 112),Z1282,Z1282⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R Z6494 u94 94) u98 98),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3317,(R Z7143 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z426 1),(R Z4712 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1413,(R (R Z5871 u112 112) u124 124),Z1413,Z1413⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z6649 u40 40) u122 122),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3525,(R Z7363 u40 40),Z3525,Z3525⟩⟩,⟨⟨(R Z697 u46 46),(R Z5001 u76 76),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1782,Z6094,Z1782,Z1782⟩,⟨Z2855,(R (R Z6832 u40 40) u94 94),Z2855,Z2855⟩,⟨Z3761,(R (R Z7633 u94 94) u98 98),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4076 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1057 86),(R (R Z5238 u20 20) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u100 Z2068 100),Z6302,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z3190,(R (R Z7026 u105 105) u122 122),Z3190,Z3190⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4250 u20 20) u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1299,(R Z5540 u124 124),Z1299,Z1299⟩,⟨(R u113 Z2529 113),(R Z6528 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,Z7215,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4772 u20 20) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1493,(R Z5960 u74 74),Z1493,Z1493⟩,⟨(R u113 Z2732 113),(R Z6710 u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3591,Z7432,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5047 u76 76) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R Z6127 u74 74) u94 94),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u88 Z2903 88),(R Z6884 u74 74),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3816,(R Z7670 u40 40),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4124 u20 20) u84 84),Z141,Z141⟩,⟨(R Z1150 u24 24),(R (R Z5263 u20 20) u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2295,(R Z6407 u94 94),Z2295,Z2295⟩,⟨(R u63 Z3241 63),(R (R Z7072 u74 74) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4410,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1341,(R Z5676 u112 112),Z1341,Z1341⟩,⟨(R u49 Z2547 49),(R (R Z6548 u98 98) u105 105),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,(R Z7248 u98 98),Z3420,Z3420⟩⟩,⟨⟨(R Z588 u44 44),(R Z4909 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1521 u22 22),Z5996,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2777 u22 22),(R (R Z6737 u74 74) u94 94),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3632,(R Z7467 u122 122),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5072 u20 20) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1896,(R (R Z6165 u74 74) u122 122),Z1896,Z1896⟩,⟨Z2976,Z6915,Z2976,Z2976⟩,⟨Z3860,(R (R Z7704 u94 94) u122 122),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3914,(R (R (R Z7748 u40 40) u98 98) u105 105),(R u65 Z23 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5161 u112 112),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z6208 u40 40),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z3082,Z6974,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4204 u20 20) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1248,(R (R (R (R Z5308 u20 20) u84 84) u112 112) u124 124),Z1248,Z1248⟩,⟨(R u110 Z2394 110),Z6464,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u63 Z3267 63),(R (R Z7120 u74 74) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u88 Z398 88),(R Z4605 u112 112),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1392,(R Z5752 u124 124),Z1392,Z1392⟩,⟨(R u113 Z2624 113),Z6618,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3495,Z7299,Z3495,Z3495⟩⟩,⟨⟨Z669,(R Z4958 u76 76),Z669,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6050,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2823 63),Z6810,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3706,(R (R Z7591 u98 98) u105 105),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4028 u107 107),Z7815,(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5220 u20 20) u84 84) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2004,(R Z6256 u98 98),Z2004,Z2004⟩,⟨(R u127 Z3153 127),(R Z6998 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z260,(R (R (R Z4237 u20 20) u84 84) u112 112),Z260,Z260⟩,⟨Z1287,Z5510,Z1287,Z1287⟩,⟨(R u49 Z2511 49),(R Z6503 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3321,(R (R (R Z7152 u40 40) u74 74) u105 105),Z3321,Z3321⟩⟩,⟨⟨Z460,(R Z4724 u124 124),Z460,Z460⟩,⟨(R (R Z1443 u76 76) u124 124),Z5886,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6663 u105 105),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3543,(R (R Z7382 u40 40) u122 122),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5008 u76 76) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1787 u36 36),(R Z6100 u122 122),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2880 u40 40),(R (R Z6838 u94 94) u122 122),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3765,(R (R Z7642 u94 94) u122 122),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4088 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5246 u20 20) u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2096,(R Z6310 u98 98),Z2096,Z2096⟩,⟨(R Z3200 u46 46),(R Z7040 u74 74),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z300,Z4320,Z300,Z300⟩,⟨Z1303,Z5556,Z1303,Z1303⟩,⟨(R u113 Z2533 113),(R (R Z6532 u94 94) u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,(R Z7226 u122 122),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4778 u20 20) u84 84) u107 107),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1497 u94 94),Z5970,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2743 113),Z6714,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3598,(R Z7441 u94 94),Z3598,Z3598⟩⟩,⟨⟨(R u79 Z749 79),(R Z5055 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,(R (R Z6132 u74 74) u98 98),Z1871,Z1871⟩,⟨Z2912,(R Z6889 u74 74),Z2912,Z2912⟩,⟨Z3826,Z7685,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4142,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u88 Z1158 88),(R (R Z5267 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2316 u46 46),Z6414,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u127 Z3249 127),(R (R Z7081 u74 74) u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4458,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1356,Z5706,Z1356,Z1356⟩,⟨(R u49 Z2551 49),(R Z6562 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3445,(R Z7255 u98 98),Z3445,Z3445⟩⟩,⟨⟨(R u15 Z621 15),(R Z4918 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6007 u105 105),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u86 Z2788 86),(R (R Z6747 u74 74) u122 122),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3639,(R Z7488 u122 122),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z768 15),Z5106,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1906,Z6170,Z1906,Z1906⟩,⟨(R Z2988 u42 42),Z6934,(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3866,(R (R (R Z7712 u40 40) u94 94) u105 105),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R (R Z7721 u94 94) u105 105),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5129,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1918,Z6186,Z1918,Z1918⟩,⟨(R u63 Z3019 63),Z6959,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4174 u112 112),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R (R Z5283 u20 20) u84 84) u124 124),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u110 Z2331 110),(R Z6428 u105 105),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u127 Z3254 127),(R (R Z7101 u74 74) u105 105),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4502,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1370,Z5724,Z1370,Z1370⟩,⟨Z2594,(R (R Z6568 u98 98) u122 122),Z2594,Z2594⟩,⟨Z3458,(R Z7265 u40 40),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6024,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u86 Z2797 86),Z6762,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3649,(R Z7577 u122 122),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3954,(R (R Z7757 u98 98) u105 105),(R u65 Z28 65)⟩,⟨(R Z914 u84 84),(R Z5192 u124 124),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u110 Z1959 110),Z6226,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R Z3097 u44 44),(R Z6981 u122 122),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4211 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1260,Z5419,Z1260,Z1260⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6472 u105 105),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z7128 u74 74) u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4676 u107 107),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1398,(R (R Z5812 u112 112) u124 124),Z1398,Z1398⟩,⟨(R u113 Z2636 113),(R (R Z6630 u40 40) u105 105),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3503,(R (R Z7343 u94 94) u98 98),Z3503,Z3503⟩⟩,⟨⟨Z682,(R (R Z4975 u76 76) u112 112),Z682,Z682⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6064 u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2837 127),(R Z6818 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3733,(R (R Z7612 u40 40) u105 105),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4044 u124 124),(R (R Z7832 u40 40) u122 122),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z5226 u20 20) u84 84),Z1023,Z1023⟩,⟨Z2025,(R Z6272 u105 105),Z2025,Z2025⟩,⟨(R u127 Z3165 127),(R Z7009 u40 40),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4242 u20 20) u84 84),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1292,(R Z5526 u107 107),Z1292,Z1292⟩,⟨(R u49 Z2518 49),(R (R Z6511 u94 94) u105 105),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,(R Z7170 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z480,(R (R Z4745 u76 76) u107 107),Z480,Z480⟩,⟨Z1452,Z5918,Z1452,Z1452⟩,⟨(R u49 Z2712 49),(R (R Z6671 u105 105) u122 122),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3561,Z7420,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z733 15),(R Z5024 u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u100 Z1801 100),(R Z6110 u74 74),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6847 u98 98) u122 122),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3774,(R Z7650 u98 98),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4108 u76 76) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R (R Z5254 u20 20) u84 84) u112 112),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2107 u42 42),Z6338,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z3225 u94 94) u122 122),(R (R Z7052 u74 74) u122 122),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4356 u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1308,(R Z5606 u124 124),Z1308,Z1308⟩,⟨(R u113 Z2540 113),(R Z6538 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,(R Z7237 u122 122),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4783 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1506,(R Z5985 u94 94),Z1506,Z1506⟩,⟨Z2755,(R Z6721 u98 98),Z2755,Z2755⟩,⟨Z3614,(R Z7450 u98 98),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5062 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1885,(R (R Z6144 u40 40) u74 74),Z1885,Z1885⟩,⟨(R u49 Z2926 49),(R Z6899 u74 74),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3842,(R (R (R Z7691 u94 94) u98 98) u105 105),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R Z7733 u98 98),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5137,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1923,(R Z6195 u98 98),Z1923,Z1923⟩,⟨(R u63 Z3031 63),(R Z6965 u105 105),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4193 u20 20) u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1218 88),(R (R (R (R Z5299 u20 20) u84 84) u107 107) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z6446 u122 122),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u127 Z3258 127),(R (R Z7108 u74 74) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4538 u112 112),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1377,(R (R Z5739 u107 107) u112 112),Z1377,Z1377⟩,⟨(R u49 Z2598 49),(R Z6580 u105 105),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3464,(R Z7275 u40 40),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R (R Z4931 u20 20) u76 76) u84 84) u107 107),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1629,(R Z6028 u122 122),Z1629,Z1629⟩,⟨Z2806,(R Z6782 u94 94),Z2806,Z2806⟩,⟨Z3680,(R (R Z7582 u94 94) u105 105),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3980,(R (R Z7768 u98 98) u122 122),(R u65 Z34 65)⟩,⟨Z937,(R (R Z5211 u20 20) u84 84),Z937,Z937⟩,⟨(R Z1973 u98 98),Z6242,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u63 Z3128 63),(R Z6989 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4219 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1267,Z5456,Z1267,Z1267⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z6490 u122 122),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3294 127),(R (R Z7134 u74 74) u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4696 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1406,(R (R Z5853 u107 107) u112 112),Z1406,Z1406⟩,⟨Z2658,(R Z6645 u40 40),Z2658,Z2658⟩,⟨Z3519,(R (R Z7352 u94 94) u122 122),Z3519,Z3519⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4989 u76 76) u124 124),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6080 u105 105),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2849 127),(R (R Z6829 u94 94) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3758,(R Z7621 u105 105),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4055 u20 20) u76 76) u84 84),Z88,Z88⟩,⟨(R Z1048 u22 22),(R (R (R Z5233 u20 20) u84 84) u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u100 Z2057 100),(R Z6290 u122 122),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3182,(R Z7019 u40 40),Z3182,Z3182⟩⟩,⟨⟨(R u86 Z283 86),(R (R (R Z4247 u20 20) u84 84) u124 124),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1296,(R Z5536 u107 107),Z1296,Z1296⟩,⟨(R u113 Z2526 113),(R Z6525 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,Z7190,Z3352,Z3352⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4769 u20 20) u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1470,Z5954,Z1470,Z1470⟩,⟨(R u49 Z2719 49),(R Z6706 u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3578,Z7426,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5032 u76 76) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6124 u74 74),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u88 Z2898 88),(R (R Z6873 u105 105) u122 122),(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3799,(R Z7660 u40 40),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4121 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1141,(R (R Z5259 u20 20) u84 84),Z1141,Z1141⟩,⟨Z2205,(R Z6348 u122 122),Z2205,Z2205⟩,⟨(R u63 Z3237 63),(R Z7066 u74 74),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4404,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R Z5659 u112 112),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R u49 Z2544 49),(R (R Z6544 u40 40) u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3415,(R Z7245 u94 94),Z3415,Z3415⟩⟩,⟨⟨Z577,(R Z4855 u112 112),Z577,Z577⟩,⟨Z1513,(R Z5990 u98 98),Z1513,Z1513⟩,⟨Z2774,(R Z6730 u122 122),Z2774,Z2774⟩,⟨Z3618,(R Z7461 u40 40),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5069 u20 20) u84 84) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1892,(R Z6160 u74 74),Z1892,Z1892⟩,⟨(R u113 Z2956 113),(R Z6907 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3849,(R Z7697 u94 94),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R Z7745 u98 98),(R u65 Z20 65)⟩,⟨Z864,Z5145,Z864,Z864⟩,⟨Z1934,Z6204,Z1934,Z1934⟩,⟨(R u127 Z3062 127),(R Z6971 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4197 u20 20) u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5304 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z6455 u98 98),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨Z3264,(R (R Z7117 u74 74) u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u88 Z391 88),Z4592,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1388,(R (R Z5748 u112 112) u124 124),Z1388,Z1388⟩,⟨(R u113 Z2621 113),(R Z6599 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3489,(R Z7291 u122 122),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R (R Z4935 u20 20) u76 76) u84 84) u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u88 Z1650 88),Z6036,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 Z2815 63),(R Z6792 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3688,(R Z7588 u98 98),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3996,(R Z7796 u122 122),(R u1 Z38 1)⟩,⟨Z960,(R (R Z5217 u20 20) u84 84),Z960,Z960⟩,⟨Z1993,(R Z6250 u94 94),Z1993,Z1993⟩,⟨(R u63 Z3140 63),(R Z6993 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z251,(R (R (R Z4232 u20 20) u84 84) u107 107),Z251,Z251⟩,⟨Z1283,(R Z5484 u112 112),Z1283,Z1283⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6495 u94 94) u98 98),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3318,(R (R Z7144 u74 74) u122 122),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4714 u112 112) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1421,(R Z5872 u124 124),Z1421,Z1421⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z6650 u40 40) u122 122),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3536,Z7368,Z3536,Z3536⟩⟩,⟨⟨(R u110 Z706 110),(R Z5004 u76 76),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1783,Z6096,Z1783,Z1783⟩,⟨Z2859,(R (R Z6833 u94 94) u105 105),Z2859,Z2859⟩,⟨Z3762,(R (R Z7636 u40 40) u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4078 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1058 86),(R (R (R Z5243 u20 20) u84 84) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u100 Z2069 100),(R Z6305 u94 94),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3192,Z7034,Z3192,Z3192⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z4251 u20 20) u84 84),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1300,Z5541,Z1300,Z1300⟩,⟨(R u113 Z2530 113),(R (R Z6529 u94 94) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,(R Z7216 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4773 u20 20) u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1494 u94 94),Z5962,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2733 113),(R Z6711 u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3593,(R (R Z7434 u94 94) u98 98),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5051 u76 76) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1863 100),(R (R Z6128 u74 74) u94 94),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u88 Z2904 88),(R Z6885 u74 74),(R u88 Z2904 88),(R u88 Z2904 88)⟩,⟨Z3817,(R Z7671 u40 40),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z146,Z4132,Z146,Z146⟩,⟨(R Z1153 u24 24),(R (R (R Z5264 u20 20) u84 84) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2312,(R Z6409 u98 98),Z2312,Z2312⟩,⟨(R u63 Z3245 63),(R Z7074 u74 74),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4436,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1343,Z5679,Z1343,Z1343⟩,⟨(R u49 Z2548 49),(R Z6558 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3432,(R Z7249 u98 98),Z3432,Z3432⟩⟩,⟨⟨(R Z590 u44 44),(R Z4910 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1526 u22 22),Z6000,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2778 u22 22),(R (R Z6738 u74 74) u98 98),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3633,(R Z7471 u40 40),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z765 15),Z5102,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1899,(R (R Z6166 u74 74) u122 122),Z1899,Z1899⟩,⟨Z2978,(R Z6921 u94 94),Z2978,Z2978⟩,⟨Z3861,(R Z7709 u94 94),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3918,(R (R Z7751 u40 40) u98 98),(R u65 Z24 65)⟩,⟨(R Z888 u20 20),Z5164,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u110 Z1952 110),(R Z6210 u105 105),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z3086,(R Z6975 u40 40),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4206 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,(R (R (R Z5309 u20 20) u84 84) u112 112),Z1254,Z1254⟩,⟨(R (R u110 Z2398 110) u112 112),(R Z6466 u40 40),(R (R u110 Z2398 110) u112 112),(R (R u110 Z2398 110) u112 112)⟩,⟨(R u63 Z3268 63),(R (R (R Z7121 u40 40) u74 74) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u88 Z399 88),(R Z4606 u112 112),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1393,(R Z5792 u112 112),Z1393,Z1393⟩,⟨(R u113 Z2632 113),Z6620,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,(R Z7300 u40 40),Z3496,Z3496⟩⟩,⟨⟨Z671,(R (R Z4962 u76 76) u112 112),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6054,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2824 63),(R Z6812 u105 105),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3716,(R Z7594 u98 98),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4034 u112 112),(R Z7816 u122 122),(R u1 Z42 1)⟩,⟨(R Z965 u84 84),(R (R Z5221 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2007,Z6260,Z2007,Z2007⟩,⟨(R u127 Z3154 127),(R Z6999 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z262,(R (R (R Z4238 u20 20) u84 84) u112 112),Z262,Z262⟩,⟨Z1288,(R Z5519 u124 124),Z1288,Z1288⟩,⟨(R u49 Z2514 49),(R Z6504 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3323,(R (R Z7155 u40 40) u74 74),Z3323,Z3323⟩⟩,⟨⟨Z462,(R Z4733 u76 76),Z462,Z462⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z5890,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2700,(R Z6664 u105 105),Z2700,Z2700⟩,⟨Z3553,(R Z7412 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z728 15),(R Z5009 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1788 u36 36),(R Z6102 u74 74),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2881 u24 24),(R Z6840 u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3767,(R Z7644 u98 98),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4092 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5247 u20 20) u84 84),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2099,(R Z6311 u98 98),Z2099,Z2099⟩,⟨(R Z3201 u46 46),(R Z7041 u74 74),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z302 15),Z4324,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1304,(R Z5581 u112 112),Z1304,Z1304⟩,⟨(R u113 Z2534 113),(R Z6534 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,(R Z7227 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4779 u20 20) u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1499,Z5972,Z1499,Z1499⟩,⟨(R u113 Z2744 113),Z6716,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3601,(R Z7442 u94 94),Z3601,Z3601⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5058 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1873,(R Z6136 u74 74),Z1873,Z1873⟩,⟨(R u49 Z2914 49),(R (R Z6890 u74 74) u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3829,(R Z7687 u122 122),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4144,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 Z1161 88),(R (R Z5277 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2318 u46 46),Z6416,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3250 127),(R Z7095 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z349,Z4470,Z349,Z349⟩,⟨Z1363,(R Z5707 u124 124),Z1363,Z1363⟩,⟨(R u113 Z2568 113),(R Z6563 u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3451,(R (R Z7256 u98 98) u122 122),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z622 15),(R Z4920 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6008 u105 105),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u86 Z2789 86),Z6752,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3641,(R Z7567 u94 94),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z786 79),(R Z5109 u107 107),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1907,Z6172,Z1907,Z1907⟩,⟨(R Z2989 u42 42),(R Z6936 u98 98),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3868,(R (R Z7715 u40 40) u94 94),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R Z7730 u94 94),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5134 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1919,(R Z6190 u94 94),Z1919,Z1919⟩,⟨(R u63 Z3023 63),(R Z6960 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4176 u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5284 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2347 u105 105),Z6438,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u127 Z3255 127),(R Z7105 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4508 u124 124),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1371,(R Z5728 u112 112),Z1371,Z1371⟩,⟨(R u49 Z2595 49),Z6572,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3460,Z7269,Z3460,Z3460⟩⟩,⟨⟨Z643,(R (R (R Z4926 u20 20) u76 76) u84 84),Z643,Z643⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6025 u122 122),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u86 Z2798 86),(R Z6768 u94 94),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3651,(R (R Z7578 u94 94) u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3966 u124 124),(R (R (R Z7758 u98 98) u105 105) u122 122),(R u65 Z29 65)⟩,⟨Z917,(R (R Z5208 u20 20) u84 84),Z917,Z917⟩,⟨(R u110 Z1964 110),(R Z6230 u122 122),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨Z3124,(R (R Z6982 u94 94) u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4212 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1262,Z5420,Z1262,Z1262⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6482,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z7129 u74 74) u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4680 u107 107) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1400,(R Z5813 u112 112),Z1400,Z1400⟩,⟨Z2645,(R (R Z6631 u40 40) u105 105),Z2645,Z2645⟩,⟨Z3505,(R Z7344 u94 94),Z3505,Z3505⟩⟩,⟨⟨Z683,(R (R Z4977 u76 76) u124 124),Z683,Z683⟩,⟨(R (R Z1733 u36 36) u42 42),Z6070,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u127 Z2840 127),(R Z6819 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3735,(R Z7616 u40 40),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4052 u76 76),(R (R Z7842 u105 105) u122 122),(R u65 Z64 65)⟩,⟨Z1037,(R (R Z5230 u20 20) u84 84),Z1037,Z1037⟩,⟨Z2027,Z6282,Z2027,Z2027⟩,⟨(R u127 Z3166 127),Z7013,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4243 u20 20) u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1293,(R Z5528 u112 112),Z1293,Z1293⟩,⟨(R u49 Z2520 49),(R (R Z6512 u94 94) u105 105),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3335,(R (R Z7171 u74 74) u122 122),Z3335,Z3335⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4747 u76 76) u112 112),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1455,(R Z5926 u40 40),Z1455,Z1455⟩,⟨(R u49 Z2713 49),(R (R Z6672 u105 105) u122 122),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3572,(R Z7422 u122 122),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5025 u76 76) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1817 u107 107),(R Z6112 u74 74),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u88 Z2889 88),Z6861,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3793,(R (R Z7651 u98 98) u122 122),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4110 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1121 86),(R (R Z5255 u20 20) u84 84),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2108 u42 42),Z6340,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3232 63),(R (R Z7057 u74 74) u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4360,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1316,(R (R Z5648 u112 112) u124 124),Z1316,Z1316⟩,⟨Z2541,(R Z6540 u98 98),Z2541,Z2541⟩,⟨Z3397,(R (R Z7238 u94 94) u98 98),Z3397,Z3397⟩⟩,⟨⟨Z567,Z4817,Z567,Z567⟩,⟨Z1507,(R Z5986 u94 94),Z1507,Z1507⟩,⟨Z2761,Z6723,Z2761,Z2761⟩,⟨Z3615,(R Z7451 u98 98),Z3615,Z3615⟩⟩,⟨⟨Z758,(R (R Z5064 u20 20) u84 84),Z758,Z758⟩,⟨Z1886,(R (R Z6146 u74 74) u105 105),Z1886,Z1886⟩,⟨(R u49 Z2927 49),(R (R Z6900 u74 74) u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3843,(R (R Z7694 u94 94) u98 98),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R Z7739 u98 98),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5139,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1924,(R Z6196 u98 98),Z1924,Z1924⟩,⟨(R u63 Z3036 63),Z6968,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4194 u20 20) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R (R Z5300 u20 20) u84 84) u107 107),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u110 Z2382 110),(R Z6448 u122 122),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u127 Z3260 127),(R (R Z7111 u40 40) u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z380,Z4542,Z380,Z380⟩,⟨Z1381,(R Z5743 u112 112),Z1381,Z1381⟩,⟨(R u49 Z2608 49),Z6590,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3465,(R Z7276 u40 40),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1630 u24 24),(R Z6030 u74 74),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2808 63),(R Z6783 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3682,(R Z7585 u94 94),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3982 u20 20) u84 84),(R Z7779 u40 40),Z35⟩,⟨(R Z940 u20 20),(R (R Z5213 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,Z6244,Z1977,Z1977⟩,⟨(R u63 Z3136 63),(R Z6990 u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z244,(R (R Z4220 u20 20) u84 84),Z244,Z244⟩,⟨Z1268,(R Z5460 u112 112),Z1268,Z1268⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z6492 u122 122),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3299 127),(R (R Z7135 u74 74) u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4704 u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1407,(R (R Z5869 u112 112) u124 124),Z1407,Z1407⟩,⟨(R Z2668 u36 36),(R Z6646 u40 40),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3521,(R Z7354 u98 98),Z3521,Z3521⟩⟩,⟨⟨(R Z694 u46 46),(R Z4991 u76 76),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1737 u42 42),Z6090,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u127 Z2850 127),(R Z6830 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3759,Z7630,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4056 u20 20) u76 76) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1051 86),(R (R Z5234 u20 20) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u100 Z2062 100),(R Z6292 u122 122),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3184,(R Z7020 u40 40),Z3184,Z3184⟩⟩,⟨⟨(R u86 Z287 86),(R (R (R Z4248 u20 20) u84 84) u124 124),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1297,(R Z5538 u112 112),Z1297,Z1297⟩,⟨(R u113 Z2527 113),(R Z6526 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3353,Z7194,Z3353,Z3353⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4770 u20 20) u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1471,Z5956,Z1471,Z1471⟩,⟨(R u113 Z2727 113),(R Z6707 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3579,(R Z7427 u40 40),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5043 u76 76) u107 107) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z6125 u74 74) u94 94),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u88 Z2900 88),Z6881,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3810,Z7665,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4122 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1142,(R (R Z5260 u20 20) u84 84),Z1142,Z1142⟩,⟨(R Z2212 u44 44),(R Z6405 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3238 63),(R Z7070 u74 74),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4406 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),Z5660,(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R u49 Z2545 49),(R (R Z6546 u98 98) u105 105),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3417,(R Z7246 u94 94),Z3417,Z3417⟩⟩,⟨⟨Z579,(R Z4872 u112 112),Z579,Z579⟩,⟨Z1516,(R Z5991 u98 98),Z1516,Z1516⟩,⟨(R Z2775 u22 22),(R Z6731 u74 74),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3619,Z7465,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5070 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1893,(R Z6162 u74 74),Z1893,Z1893⟩,⟨(R (R Z2961 u105 105) u122 122),Z6909,(R (R Z2961 u105 105) u122 122),(R (R Z2961 u105 105) u122 122)⟩,⟨Z3854,(R (R Z7698 u40 40) u94 94),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3898 u76 76),(R Z7746 u98 98),(R u65 Z21 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z5146 u124 124),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1943,(R Z6205 u40 40),Z1943,Z1943⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z6972 u98 98),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4199 u20 20) u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1235,(R (R (R Z5305 u20 20) u84 84) u124 124),Z1235,Z1235⟩,⟨(R u110 (R u106 Z2392 106) 110),(R Z6456 u98 98),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u63 Z3265 63),(R (R (R Z7118 u74 74) u94 94) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u88 Z395 88),(R Z4600 u107 107),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1389,(R Z5749 u112 112),Z1389,Z1389⟩,⟨(R u113 Z2622 113),(R Z6600 u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3491,(R Z7292 u122 122),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1655 u94 94),Z6038,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u63 Z2820 63),(R Z6807 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3697,(R Z7589 u98 98),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4006,(R Z7801 u40 40),(R u1 Z39 1)⟩,⟨Z961,(R (R (R Z5218 u20 20) u84 84) u112 112),Z961,Z961⟩,⟨(R Z2001 u40 40),(R Z6252 u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3151 127),(R (R Z6994 u40 40) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z256,(R (R Z4234 u20 20) u84 84),Z256,Z256⟩,⟨Z1285,(R Z5486 u124 124),Z1285,Z1285⟩,⟨(R u49 Z2509 49),(R (R Z6496 u94 94) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,(R Z7149 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4716 u112 112) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5879,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u100 Z2679 100),(R (R Z6651 u40 40) u122 122),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3540,(R (R Z7377 u40 40) u105 105),Z3540,Z3540⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z5006 u76 76) u107 107),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1785,(R Z6098 u122 122),Z1785,Z1785⟩,⟨Z2860,(R Z6836 u94 94),Z2860,Z2860⟩,⟨Z3763,(R Z7640 u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4085 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1075,(R (R Z5244 u20 20) u84 84),Z1075,Z1075⟩,⟨(R Z2080 u112 112),(R Z6306 u94 94),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3195,(R Z7035 u122 122),Z3195,Z3195⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z4252 u20 20) u84 84),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1301,(R Z5553 u107 107),Z1301,Z1301⟩,⟨(R u113 Z2531 113),(R (R Z6530 u94 94) u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,(R Z7217 u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4775 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1495 u94 94),Z5964,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2738 113),(R Z6712 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3595,(R Z7436 u94 94),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z6130 u74 74) u98 98),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u88 Z2905 88),(R Z6886 u74 74),(R u88 Z2905 88),(R u88 Z2905 88)⟩,⟨Z3820,(R (R Z7672 u40 40) u122 122),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z152,Z4136,Z152,Z152⟩,⟨(R Z1154 u24 24),(R (R Z5265 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2313,(R Z6410 u98 98),Z2313,Z2313⟩,⟨(R u63 Z3247 63),(R (R Z7075 u40 40) u74 74),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4448 u107 107),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1350,(R Z5702 u112 112),Z1350,Z1350⟩,⟨(R u49 Z2549 49),(R Z6559 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3434,(R (R Z7250 u40 40) u98 98),Z3434,Z3434⟩⟩,⟨⟨Z618,(R Z4912 u76 76),Z618,Z618⟩,⟨Z1553,(R Z6004 u40 40),Z1553,Z1553⟩,⟨(R Z2779 u22 22),(R (R Z6741 u40 40) u74 74),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3635,(R Z7472 u40 40),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z766 15),Z5103,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1901,(R (R Z6167 u74 74) u122 122),Z1901,Z1901⟩,⟨(R Z2986 u42 42),(R Z6922 u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3863,(R Z7710 u94 94),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3922,(R (R Z7752 u40 40) u98 98),(R u65 Z25 65)⟩,⟨(R Z889 u22 22),Z5171,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1953,(R Z6212 u105 105),Z1953,Z1953⟩,⟨(R Z3094 u44 44),(R Z6976 u105 105),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4208 u20 20) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1256,(R (R (R Z5310 u20 20) u84 84) u124 124),Z1256,Z1256⟩,⟨Z2401,(R Z6467 u40 40),Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R (R Z7125 u74 74) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z401,(R Z4608 u112 112),Z401,Z401⟩,⟨Z1394,(R (R Z5803 u107 107) u112 112),Z1394,Z1394⟩,⟨(R u113 Z2633 113),Z6622,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3498,Z7330,Z3498,Z3498⟩⟩,⟨⟨Z676,(R Z4966 u76 76),Z676,Z676⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6058 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2826 63),Z6815,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3719,(R Z7595 u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4036 u112 112),(R Z7817 u122 122),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R (R Z5222 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2015,Z6264,Z2015,Z2015⟩,⟨(R u127 Z3162 127),(R (R Z7000 u98 98) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4239 u20 20) u84 84) u112 112),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1289,Z5520,Z1289,Z1289⟩,⟨(R u49 Z2515 49),(R (R Z6505 u40 40) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R (R Z7156 u40 40) u74 74),Z3324,Z3324⟩⟩,⟨⟨Z470,(R (R (R Z4734 u20 20) u76 76) u84 84),Z470,Z470⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5906,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2701 49),(R Z6667 u105 105),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3557,(R Z7413 u98 98),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5010 u76 76) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1789 u36 36),(R Z6104 u74 74),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6841 u40 40) u98 98),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3769,(R (R Z7645 u40 40) u98 98),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4098 u76 76) u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1108 86),(R (R Z5249 u20 20) u84 84),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2102,Z6317,Z2102,Z2102⟩,⟨(R Z3203 u46 46),(R (R Z7042 u74 74) u94 94),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z305 15),Z4336,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1305,(R Z5583 u112 112),Z1305,Z1305⟩,⟨(R u113 Z2535 113),(R Z6535 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3392,(R Z7228 u98 98),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z530 15),(R (R (R Z4780 u20 20) u84 84) u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1501,Z5978,Z1501,Z1501⟩,⟨(R u113 Z2745 113),Z6718,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3603,(R (R Z7443 u94 94) u122 122),Z3603,Z3603⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5059 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1874,(R Z6138 u74 74),Z1874,Z1874⟩,⟨(R u49 Z2917 49),(R (R Z6891 u74 74) u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3830,(R (R Z7688 u94 94) u98 98),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4146,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 Z1162 88),(R (R (R Z5279 u20 20) u84 84) u107 107),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2319 u46 46),Z6418,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3251 127),(R (R Z7096 u74 74) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z353,Z4480,Z353,Z353⟩,⟨Z1364,Z5717,Z1364,Z1364⟩,⟨(R u113 Z2571 113),(R Z6564 u98 98),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3452,Z7257,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6018,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u86 Z2792 86),(R Z6753 u94 94),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3642,(R Z7568 u98 98),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z787 79),(R Z5111 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1911,Z6174,Z1911,Z1911⟩,⟨(R Z2990 u42 42),Z6938,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3873,(R (R Z7716 u40 40) u94 94),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R (R Z7731 u94 94) u122 122),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5135,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1920,(R Z6192 u94 94),Z1920,Z1920⟩,⟨(R u63 Z3024 63),(R Z6961 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z194,Z4185,Z194,Z194⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z5288 u20 20) u84 84) u112 112),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u110 (R u106 Z2379 106) 110),Z6442,(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u127 Z3256 127),(R (R Z7106 u74 74) u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4510,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1375,(R Z5730 u124 124),Z1375,Z1375⟩,⟨(R u49 Z2596 49),(R Z6576 u40 40),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3462,Z7270,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4928 u20 20) u76 76) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1606,(R Z6026 u122 122),Z1606,Z1606⟩,⟨(R u86 Z2799 86),Z6780,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3661,(R Z7579 u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3976 u76 76),(R Z7766 u98 98),(R u65 Z30 65)⟩,⟨Z934,(R (R Z5209 u20 20) u84 84),Z934,Z934⟩,⟨(R u110 Z1965 110),(R Z6231 u122 122),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u63 Z3125 63),(R Z6984 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4217 u20 20) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1264,(R Z5427 u112 112),Z1264,Z1264⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6484,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),(R (R (R Z7130 u40 40) u74 74) u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4684 u107 107),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1401,(R Z5814 u124 124),Z1401,Z1401⟩,⟨Z2647,(R (R Z6632 u40 40) u105 105),Z2647,Z2647⟩,⟨Z3506,(R (R Z7346 u40 40) u94 94),Z3506,Z3506⟩⟩,⟨⟨Z685,(R Z4980 u76 76),Z685,Z685⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z6075 u40 40),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u127 Z2846 127),Z6827,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3739,(R (R Z7617 u40 40) u122 122),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4053 u20 20) u76 76) u84 84),(R Z7852 u122 122),(R u65 Z67 65)⟩,⟨Z1038,(R (R (R Z5231 u20 20) u84 84) u112 112),Z1038,Z1038⟩,⟨Z2028,Z6286,Z2028,Z2028⟩,⟨Z3175,(R Z7015 u122 122),Z3175,Z3175⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4244 u20 20) u84 84),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1294,Z5531,Z1294,Z1294⟩,⟨(R u49 Z2524 49),(R Z6522 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3341,(R (R Z7172 u74 74) u122 122),Z3341,Z3341⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4751 u20 20) u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1464,Z5942,Z1464,Z1464⟩,⟨(R u49 Z2717 49),Z6702,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3575,(R Z7423 u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z736 15),(R Z5026 u76 76),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z6118 u74 74),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u88 Z2892 88),(R Z6867 u40 40),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3794,(R Z7653 u40 40),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4112 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R (R Z5256 u20 20) u84 84) u124 124),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2203,Z6344,Z2203,Z2203⟩,⟨(R u63 Z3233 63),(R (R Z7058 u74 74) u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4364 u124 124),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1335 u74 74) u94 94),Z5654,(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R u49 Z2542 49),(R (R Z6542 u40 40) u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3399,(R Z7240 u94 94),Z3399,Z3399⟩⟩,⟨⟨Z568,(R Z4822 u112 112),Z568,Z568⟩,⟨Z1510,(R Z5987 u94 94),Z1510,Z1510⟩,⟨Z2764,(R Z6724 u40 40),Z2764,Z2764⟩,⟨Z3616,(R (R Z7452 u98 98) u122 122),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5067 u20 20) u84 84) u107 107),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1887,(R (R Z6147 u74 74) u105 105),Z1887,Z1887⟩,⟨(R u49 Z2932 49),Z6905,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3847,(R (R Z7695 u94 94) u98 98),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R (R Z7740 u98 98) u122 122),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5140,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1930,Z6200,Z1930,Z1930⟩,⟨(R u63 Z3037 63),Z6969,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4195 u20 20) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R (R Z5301 u20 20) u84 84) u107 107) u124 124),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u110 Z2383 110),(R Z6450 u94 94),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u127 Z3261 127),(R Z7115 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4546 u124 124),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1382,(R Z5745 u124 124),Z1382,Z1382⟩,⟨(R u49 Z2609 49),Z6592,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3467,(R (R Z7277 u40 40) u122 122),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R (R Z4933 u20 20) u76 76) u84 84) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1631 u24 24),(R Z6032 u74 74),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2811 63),Z6785,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3684,(R Z7586 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3984 u20 20) u84 84),(R (R Z7781 u40 40) u122 122),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R (R Z5214 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1989,Z6246,Z1989,Z1989⟩,⟨(R u63 Z3137 63),(R (R Z6991 u94 94) u122 122),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z247,(R (R Z4222 u20 20) u84 84),Z247,Z247⟩,⟨Z1280,(R Z5462 u124 124),Z1280,Z1280⟩,⟨(R (R Z2477 u44 44) u46 46),(R (R Z6493 u94 94) u98 98),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R (R Z3316 u112 112) u124 124),(R (R (R Z7136 u74 74) u98 98) u122 122),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4710 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1410,(R Z5870 u112 112),Z1410,Z1410⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6647 u40 40),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3524,(R Z7360 u98 98),Z3524,Z3524⟩⟩,⟨⟨(R Z695 u46 46),(R Z4993 u76 76),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1765,Z6092,Z1765,Z1765⟩,⟨(R u127 Z2852 127),(R Z6831 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3760,(R Z7632 u122 122),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4064 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u86 Z1053 86),(R (R Z5236 u20 20) u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u100 Z2063 100),Z6298,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z3188,(R (R Z7021 u40 40) u122 122),Z3188,Z3188⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z4249 u20 20) u84 84),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1298,Z5539,Z1298,Z1298⟩,⟨(R u113 Z2528 113),(R Z6527 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3355,(R Z7195 u40 40),Z3355,Z3355⟩⟩,⟨⟨Z512,(R (R Z4771 u20 20) u84 84),Z512,Z512⟩,⟨Z1492,(R Z5959 u74 74),Z1492,Z1492⟩,⟨(R u113 Z2731 113),(R Z6708 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3589,Z7431,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5044 u76 76) u107 107),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z6126 u74 74) u94 94),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u88 Z2901 88),(R Z6883 u122 122),(R u88 Z2901 88),(R u88 Z2901 88)⟩,⟨Z3813,(R (R Z7667 u40 40) u105 105),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4123 u20 20) u84 84),Z139,Z139⟩,⟨Z1148,(R (R (R Z5262 u20 20) u84 84) u107 107),Z1148,Z1148⟩,⟨(R Z2214 u44 44),(R Z6406 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3240 63),(R (R Z7071 u74 74) u94 94),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4408 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z5661 u124 124),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R u49 Z2546 49),(R (R Z6547 u98 98) u105 105),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,(R (R Z7247 u94 94) u122 122),Z3418,Z3418⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4904 u20 20) u76 76) u84 84),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1519,(R Z5992 u98 98),Z1519,Z1519⟩,⟨(R Z2776 u22 22),(R Z6736 u74 74),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3620,Z7466,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5071 u20 20) u84 84) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1894,(R Z6164 u74 74),Z1894,Z1894⟩,⟨Z2966,(R Z6910 u40 40),Z2966,Z2966⟩,⟨Z3858,(R Z7703 u94 94),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3902,(R (R Z7747 u98 98) u122 122),(R u65 Z22 65)⟩,⟨(R (R Z886 u20 20) u22 22),Z5147,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z6207 u40 40),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨Z3073,Z6973,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4200 u20 20) u84 84),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1236,(R (R (R Z5307 u20 20) u84 84) u112 112),Z1236,Z1236⟩,⟨(R u110 (R u106 Z2393 106) 110),Z6460,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u63 Z3266 63),(R (R Z7119 u74 74) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u88 Z396 88),Z4604,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1390,Z5751,Z1390,Z1390⟩,⟨(R u113 Z2623 113),(R Z6604 u40 40),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3493,Z7295,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z660 79),(R Z4955 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1659,Z6042,Z1659,Z1659⟩,⟨(R u63 Z2821 63),(R Z6808 u98 98),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3703,(R (R Z7590 u40 40) u98 98),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4016,(R Z7805 u105 105),(R u1 Z40 1)⟩,⟨Z963,(R (R Z5219 u20 20) u84 84),Z963,Z963⟩,⟨(R Z2002 u40 40),(R Z6254 u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3152 127),(R (R Z6995 u98 98) u105 105),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z258,(R (R Z4236 u20 20) u84 84),Z258,Z258⟩,⟨Z1286,Z5509,Z1286,Z1286⟩,⟨(R u49 Z2510 49),(R Z6500 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,(R Z7150 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R (R Z455 u74 74) u105 105),(R Z4722 u124 124),(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5882 u74 74),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u100 Z2685 100),(R (R Z6652 u40 40) u122 122),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3542,(R Z7381 u40 40),Z3542,Z3542⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z5007 u76 76),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R Z1786 u36 36),(R Z6099 u122 122),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2870,(R Z6837 u94 94),Z2870,Z2870⟩,⟨Z3764,(R Z7641 u94 94),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4086 u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R (R Z5245 u20 20) u84 84) u124 124),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2095,(R Z6308 u94 94),Z2095,Z2095⟩,⟨(R Z3198 u46 46),(R Z7036 u122 122),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z295,Z4316,Z295,Z295⟩,⟨Z1302,(R Z5555 u112 112),Z1302,Z1302⟩,⟨(R u113 Z2532 113),(R (R Z6531 u94 94) u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3375,(R Z7220 u40 40),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4776 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1496 u94 94),Z5968,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2739 113),(R Z6713 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3596,(R (R Z7437 u40 40) u94 94),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5053 u76 76) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 (R Z1867 u98 98) 100),(R (R Z6131 u74 74) u98 98),(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨Z2906,(R Z6888 u74 74),Z2906,Z2906⟩,⟨Z3823,(R Z7676 u105 105),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4140,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1156 88),(R (R (R Z5266 u20 20) u84 84) u124 124),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2314,(R Z6411 u98 98),Z2314,Z2314⟩,⟨(R u127 Z3248 127),(R Z7080 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4454 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1355,(R Z5704 u112 112),Z1355,Z1355⟩,⟨(R u49 Z2550 49),(R Z6560 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3437,(R Z7254 u98 98),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4917 u76 76) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6006 u105 105),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u86 Z2783 86),(R Z6746 u74 74),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3637,(R (R Z7473 u40 40) u122 122),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z767 15),Z5104,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1905,(R (R Z6168 u74 74) u122 122),Z1905,Z1905⟩,⟨Z2987,(R Z6925 u40 40),Z2987,Z2987⟩,⟨Z3864,(R (R Z7711 u94 94) u122 122),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R (R (R Z7753 u40 40) u98 98) u122 122),(R u65 Z26 65)⟩,⟨(R u86 Z907 86),(R Z5189 u112 112),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z1954,Z6222,Z1954,Z1954⟩,⟨(R Z3095 u44 44),Z6979,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4209 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1257,(R (R Z5311 u20 20) u84 84),Z1257,Z1257⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6468 u40 40),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z7126 u74 74) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z406,(R Z4616 u124 124),Z406,Z406⟩,⟨Z1395,(R Z5804 u107 107),Z1395,Z1395⟩,⟨(R u113 Z2634 113),(R Z6626 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3500,(R Z7336 u40 40),Z3500,Z3500⟩⟩,⟨⟨Z677,(R Z4968 u76 76),Z677,Z677⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6060 u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2829,Z6816,Z2829,Z2829⟩,⟨Z3722,(R (R Z7596 u98 98) u122 122),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4038,(R (R Z7821 u40 40) u105 105),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R (R Z5223 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2016,(R Z6268 u40 40),Z2016,Z2016⟩,⟨(R u127 Z3163 127),(R Z7002 u40 40),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z269,(R (R (R Z4240 u20 20) u84 84) u112 112),Z269,Z269⟩,⟨Z1290,Z5521,Z1290,Z1290⟩,⟨(R u49 Z2516 49),(R (R Z6506 u40 40) u94 94),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3325,(R (R (R Z7157 u40 40) u74 74) u122 122),Z3325,Z3325⟩⟩,⟨⟨Z471,(R Z4740 u76 76),Z471,Z471⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5910 u94 94),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2706 49),(R Z6668 u105 105),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3559,Z7415,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z731 15),(R Z5011 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1797 100),(R Z6106 u74 74),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6842 u98 98) u105 105),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3771,(R (R Z7646 u98 98) u105 105),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4100 u76 76) u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R (R Z5252 u20 20) u84 84) u107 107),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R Z2104 u42 42),Z6319,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u110 Z3211 110),(R (R Z7043 u74 74) u98 98),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u15 Z308 15),Z4340,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1306,Z5587,Z1306,Z1306⟩,⟨(R u113 Z2536 113),(R Z6536 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3393,(R Z7231 u40 40),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4781 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1503,Z5982,Z1503,Z1503⟩,⟨Z2750,Z6719,Z2750,Z2750⟩,⟨Z3604,(R Z7445 u98 98),Z3604,Z3604⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5060 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1879,(R Z6140 u74 74),Z1879,Z1879⟩,⟨(R u49 Z2920 49),(R Z6893 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3831,(R (R Z7689 u94 94) u98 98),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4160,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1167,(R (R (R Z5281 u20 20) u84 84) u112 112),Z1167,Z1167⟩,⟨(R u110 Z2329 110),(R Z6422 u40 40),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3252 127),(R (R Z7097 u74 74) u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z354,(R Z4492 u107 107),Z354,Z354⟩,⟨Z1366,(R Z5721 u112 112),Z1366,Z1366⟩,⟨(R u113 Z2574 113),(R (R Z6566 u98 98) u122 122),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3455,(R Z7258 u40 40),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6020,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u86 Z2794 86),(R Z6754 u98 98),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3644,(R Z7571 u40 40),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z792 79),Z5114,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1912,Z6176,Z1912,Z1912⟩,⟨(R Z2991 u42 42),(R Z6939 u40 40),(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3874,(R (R (R Z7717 u40 40) u94 94) u122 122),Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26575 ok26575)
