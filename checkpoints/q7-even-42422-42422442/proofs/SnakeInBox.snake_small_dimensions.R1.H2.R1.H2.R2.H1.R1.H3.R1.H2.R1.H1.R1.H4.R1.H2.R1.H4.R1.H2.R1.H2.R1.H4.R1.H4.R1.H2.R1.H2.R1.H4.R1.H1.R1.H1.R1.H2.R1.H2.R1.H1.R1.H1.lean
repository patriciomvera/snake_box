import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s33682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 57349) (lf 57349)) (node (lf 57728185999369) (lf 8855220874082240544808) (lf 57728185999369) (lf 57728185999369)) (node (lf 1486246156249423882) (lf 127553751547942) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 68726792478797) (lf 972885277557784644) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7379454313395251101828) (lf 7379454313390888255504) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7583670289) (lf 8855355985369596788782) (lf 7583670289) (lf 7583670289)) (node (lf 119311307530389) (lf 1130533264412213352) (lf 119311307530389) (lf 119311307530389)) (lf 7584194665)) (node (node (lf 44531361898509) (lf 100066832859176) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107989974220161174) (lf 1130531058946473992) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728715) (lf 9076842994153359736840) (lf 1728715) (lf 1728715)) (lf 2056427)) (node (node (lf 156134677839884) (lf 117661166649416) (lf 156134677839884) (lf 156134677839884)) (node (lf 12819292335) (lf 1130493676355878932) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1153040261929697302) (lf 7315726437) (lf 7315726437)) (lf 3457297))) (node (node (node (lf 2483101701) (lf 3195245) (lf 2483101701) (lf 2483101701)) (node (lf 11745452171) (lf 8855337967672552390696) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 1044936279022436408) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 1071984262045827152) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5167521805) (lf 7822203192758487072784) (lf 5167521805) (lf 5167521805)) (node (lf 16308936883) (lf 109963377180726) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834291348) (lf 1130537662861443182) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16577896691)) (node (node (lf 5570207763) (lf 117659287601196) (lf 5570207763) (lf 5570207763)) (node (lf 516157) (lf 1130493675819008012) (lf 516157) (lf 516157)) (node (lf 15101305045) (lf 1044912086343876620) (lf 15101305045) (lf 15101305045)) (lf 9445881521099734106334)) (node (node (lf 12886196368) (lf 138552693194836) (lf 12886196368) (lf 12886196368)) (node (lf 11953940561512800755716) (lf 738675561106538518) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15906676901) (lf 1153022670682914852) (lf 15906676901) (lf 15906676901)) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763674276) (lf 8855220876281263800364) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395977) (lf 1071964473856475204) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574767) (lf 1153051262549065832) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918828891648401546) (lf 9371846788543219826704) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 99517816152213) (lf 9371900864724097204300) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134423) (lf 1153003977105915912) (lf 14430134423) (lf 14430134423)) (lf 139104664461493)) (node (node (lf 117110136283269) (lf 138550143057966) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056347) (lf 1130534357749841932) (lf 2056347) (lf 2056347)) (node (lf 17114603743) (lf 9076536752677232869390) (lf 17114603743) (lf 17114603743)) (lf 1157564759124345024)) (node (node (lf 125906229436549) (lf 6346436652957855711262) (lf 125906229436549) (lf 125906229436549)) (node (lf 1761481) (lf 1130537656955863062) (lf 1761481) (lf 1761481)) (node (lf 1958119) (lf 8781695104366632828964) (lf 1958119) (lf 1958119)) (lf 3277113))) (node (node (node (lf 1122313) (lf 94567664025616) (lf 1122313) (lf 1122313)) (node (lf 130854635823246) (lf 131952938975276) (lf 130854635823246) (lf 130854635823246)) (node (lf 12470512451469814947858) (lf 134150821412944) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 17114718443)) (node (node (lf 96216999387271) (lf 94568603549726) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339772796951) (lf 698139315229851656) (lf 31339772796951) (lf 31339772796951)) (node (lf 123159866687700) (lf 882780299124572168) (lf 123159866687700) (lf 123159866687700)) (lf 135805995245751)) (node (node (lf 100615985488019) (lf 123157516910646) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091061) (lf 85221681266702) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942040) (lf 8560027921910960783380) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3514795)) (node (node (lf 57727112241189) (lf 6641602578033813061672) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333810761) (lf 1130533259848810532) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789388457) (lf 140751984590886) (lf 132506789388457) (lf 132506789388457)) (lf 3342661)))) (node (node (node (node (lf 155659) (lf 3539297) (lf 155659) (lf 155659)) (node (lf 128105521160329) (lf 7379508369780556333096) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925323) (lf 130852286480422) (lf 1925323) (lf 1925323)) (node (lf 62129722466349) (lf 8560262135479863541828) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1138699) (lf 9371702673355143708688) (lf 1138699) (lf 1138699)) (node (lf 7583834129) (lf 9371909855430677545006) (lf 7583834129) (lf 7583834129)) (node (lf 121510599237781) (lf 1130538761970434152) (lf 121510599237781) (lf 121510599237781)) (lf 141303419363565)) (node (node (lf 1140957193) (lf 123156577386536) (lf 1140957193) (lf 1140957193)) (node (lf 35737953542185) (lf 1130534357481406472) (lf 35737953542185) (lf 35737953542185)) (node (lf 1663131) (lf 639588118269378572) (lf 1663131) (lf 1663131)) (lf 141304224719085)) (node (node (lf 1302559) (lf 138551887888456) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 882790749048438804) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 1153055655092715542) (lf 7852630117) (lf 7852630117)) (lf 3277079))) (node (node (node (lf 4630618117) (lf 3244399) (lf 4630618117) (lf 4630618117)) (node (lf 3020251173) (lf 7822338313941447966760) (lf 3020251173) (lf 3020251173)) (node (lf 1062970472097464516) (lf 1130534360702631992) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057627309) (lf 1108015258624950352) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5167751181) (lf 7379508356586416799760) (lf 5167751181) (lf 5167751181)) (node (lf 1089971177462849682) (lf 116561118134336) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 65426781003799) (lf 1130538762775740532) (lf 65426781003799) (lf 65426781003799)) (lf 16577880243)) (node (node (lf 12013723795) (lf 138550008840236) (lf 12013723795) (lf 12013723795)) (node (lf 1548459) (lf 1130504670935449612) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 1153040261258608652) (lf 16980353237) (lf 16980353237)) (lf 9408965512754617893054)) (node (node (lf 15033958544) (lf 138552827412566) (lf 15033958544) (lf 15033958544)) (node (lf 125907840344261) (lf 1130504671606538262) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041038983332) (lf 8781532974780047196196) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3227943))) (node (node (node (lf 1006706695) (lf 3391869) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763625100) (lf 8855247897879028072492) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62127843418129) (lf 1107993270875504708) (lf 62127843418129) (lf 62127843418129)) (lf 13503584177088541573166)) (node (node (lf 25840603766799) (lf 9371864802941729341456) (lf 25840603766799) (lf 25840603766799)) (node (lf 103916265447573) (lf 139652204838996) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 9076536749378697986056) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1135041812513980596)) (node (node (lf 954862087049461892) (lf 116560312827956) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575917) (lf 1130538755796418572) (lf 4362575917) (lf 4362575917)) (node (lf 2089183) (lf 7969822180245194080270) (lf 2089183) (lf 2089183)) (lf 3162371)) (node (node (lf 1026919682631049348) (lf 7379472335485979164702) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14430052487) (lf 90170355662884) (lf 14430052487) (lf 14430052487)) (node (lf 57731139051561) (lf 9076861023945032040484) (lf 57731139051561) (lf 57731139051561)) (lf 3522875))) (node (node (node (lf 9740205152082650513412) (lf 105562780467216) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154485265) (lf 7527091332868290822190) (lf 3154485265) (lf 3154485265)) (node (lf 16309215443) (lf 17181139024) (lf 16309215443) (lf 16309215443)) (lf 140203773452463)) (node (node (lf 11745239183) (lf 105563719991326) (lf 11745239183) (lf 11745239183)) (node (lf 65424767508503) (lf 1130493675550572552) (lf 65424767508503) (lf 65424767508503)) (node (lf 778333) (lf 1153029265873731592) (lf 778333) (lf 778333)) (lf 135805189939383)) (node (node (lf 118208171532423) (lf 139650191573046) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592303) (lf 1044920335231418382) (lf 4362592303) (lf 4362592303)) (node (lf 876647) (lf 1153040261795479572) (lf 876647) (lf 876647)) (lf 3211529)) (node (node (lf 31338833174537) (lf 7527046293573482151976) (lf 31338833174537) (lf 31338833174537)) (node (lf 14564270277) (lf 1107975678689460260) (lf 14564270277) (lf 14564270277)) (node (lf 8855486620552901755048) (lf 7969876246530466807864) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 3260771) (lf 1204357) (lf 1204357)) (node (lf 1044936279962452104) (lf 7896026211044618059816) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535388921925) (lf 138005219033126) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016382146554406048989228) (lf 1153049061109858372) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9597722763) (lf 7527046280379342618640) (lf 9597722763) (lf 9597722763)) (node (lf 11216124835161132335120) (lf 100067638165556) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 134705007206597) (lf 1130534364192292972) (lf 134705007206597) (lf 134705007206597)) (lf 1153054011731837160)) (node (node (lf 79724190736521) (lf 139649252048936) (lf 79724190736521) (lf 79724190736521)) (node (lf 106115288719541) (lf 1130538755527983112) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321741) (lf 738667310071709708) (lf 6510321741) (lf 6510321741)) (lf 9445872513900345000124)) (node (node (lf 1288081174635470862) (lf 123158993305676) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1441187619047702584) (lf 1130531059751780372) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 90165322498084) (lf 7852564517) (lf 7852564517)) (lf 3490077))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 117659019165736) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 107762542051396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 8707908156658962727000) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552835723) (lf 100065222246416) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864371) (lf 112163608428616) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415315) (lf 5239505895649074839560) (lf 135804250415315) (lf 135804250415315)) (lf 68727329169461)) (node (node (lf 1220629) (lf 105564793733166) (lf 1220629) (lf 1220629)) (node (lf 1564843) (lf 137998105182220) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 6051207674188580175886) (lf 6510338135) (lf 6510338135)) (lf 141304358904033)) (node (node (lf 10773348927599102173188) (lf 138553498501216) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 125908377247941) (lf 137998776270870) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 1062939679261327396) (lf 7047274535) (lf 7047274535)) (lf 3391789))) (node (node (node (lf 2617368583) (lf 3539325) (lf 2617368583) (lf 2617368583)) (node (lf 7449468967) (lf 7527172396562072010796) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192721) (lf 118757658394704) (lf 62128917192721) (lf 62128917192721)) (lf 16175194347)) (node (node (lf 9961376916589078724614) (lf 117657408552976) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702322458773) (lf 138554572243056) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287332425) (lf 972852292208607240) (lf 53332287332425) (lf 53332287332425)) (lf 1135041811574325428)) (node (node (lf 30238650327059) (lf 1474612) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389107765) (lf 738675560569667598) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348696) (lf 1044913185855504398) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227907)) (node (node (lf 10846928735012546469894) (lf 9371765731446508404766) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 126458200129670) (lf 1130511269615927332) (lf 126458200129670) (lf 126458200129670)) (node (lf 108807456308923179341512744) (lf 1107986671322202150) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506497))) (node (node (node (lf 110510650499207) (lf 117657408552976) (lf 110510650499207) (lf 110510650499207)) (node (lf 7583686697) (lf 8855301942174068244526) (lf 7583686697) (lf 7583686697)) (node (lf 1744981) (lf 1062968269717995608) (lf 1744981) (lf 1744981)) (lf 1974385)) (node (node (lf 96217938911367) (lf 117658348077086) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802505339063) (lf 1130504670667014152) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810643) (lf 1071931485487497224) (lf 1810643) (lf 1810643)) (lf 1112522164304265398)) (node (node (lf 963857191810515078) (lf 117660629778496) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523341879) (lf 1071941932995690510) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 7231862349700968775702) (lf 1892581) (lf 1892581)) (lf 3326217)) (node (node (lf 2751766537) (lf 94569274638376) (lf 2751766537) (lf 2751766537)) (node (lf 14564270217) (lf 101165472088102) (lf 14564270217) (lf 14564270217)) (node (lf 7449976939) (lf 1044936275599687736) (lf 7449976939) (lf 7449976939)) (lf 3277145)))) (node (node (node (node (lf 80273610948740) (lf 3228009) (lf 80273610948740) (lf 80273610948740)) (node (lf 3154485291) (lf 105564391079976) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 1130511270958104632) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 1071975465952673872) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7453250302387237781643) (lf 6715398548333900709904) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 9298239976024551850036) (lf 3691421747) (lf 3691421747)) (node (lf 8117540287063797563540) (lf 1108015258960576620) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140753663525096)) (node (node (lf 79724123619464) (lf 105564659515436) (lf 79724123619464) (lf 79724123619464)) (node (lf 105565532897460) (lf 698139315498287116) (lf 105565532897460) (lf 105565532897460)) (node (lf 761941) (lf 7969822179145682452492) (lf 761941) (lf 761941)) (lf 14093884496544902398014)) (node (node (lf 12953313425) (lf 139651667968076) (lf 12953313425) (lf 12953313425)) (node (lf 1153027620231151800) (lf 1130534358286712852) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 1107975676205776932) (lf 15638241477) (lf 15638241477)) (lf 3490079))) (node (node (node (lf 10000375941) (lf 3162487) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 139649252048936) (lf 130303739125901) (lf 130303739125901)) (node (lf 1958111) (lf 1044942876092203076) (lf 1958111) (lf 1958111)) (node (lf 9298240007368015970476) (lf 1153055659521900632) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112711552835717) (lf 105562780467216) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864341) (lf 138551887888456) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577667287) (lf 639585919246123016) (lf 16577667287) (lf 16577667287)) (lf 139104664576213)) (node (node (lf 5704425477) (lf 117659421818926) (lf 5704425477) (lf 5704425477)) (node (lf 1466523) (lf 1130531059214909452) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 7969732108252646506510) (lf 6376054815) (lf 6376054815)) (lf 141304224686273)) (node (node (lf 99517145063557) (lf 139654083887216) (lf 99517145063557) (lf 99517145063557)) (node (lf 954875284611965060) (lf 1062934734277804054) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16040927463) (lf 140748494864420) (lf 16040927463) (lf 16040927463)) (lf 3309873))) (node (node (node (lf 1122439) (lf 3506559) (lf 1122439) (lf 1122439)) (node (lf 104465350082702) (lf 8855355984270085161004) (lf 104465350082702) (lf 104465350082702)) (node (lf 12396716473473078722576) (lf 129752774836304) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 132507192058031)) (node (node (lf 87420906365067) (lf 138548129792016) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002839869819446395028) (lf 698134917183275016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509781) (lf 828737103596027912) (lf 123709622509781) (lf 123709622509781)) (lf 69826975031351)) (node (node (lf 10256632915856606773254) (lf 109963377180726) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559221) (lf 828747553117241358) (lf 12953559221) (lf 12953559221)) (node (lf 15101321433) (lf 1153040261392826382) (lf 15101321433) (lf 15101321433)) (lf 3326211)) (node (node (lf 10847144912193109417990) (lf 8855446048566051340318) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120437257) (lf 1130522264732368932) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404873) (lf 130849266335782) (lf 132506789404873) (lf 132506789404873)) (lf 3195205))) (node (node (node (lf 110512261111941) (lf 139647641436176) (lf 110512261111941) (lf 110512261111941)) (node (lf 3020234769) (lf 109962840309806) (lf 3020234769) (lf 3020234769)) (node (lf 64327403610133) (lf 1130537661385048152) (lf 64327403610133) (lf 64327403610133)) (lf 62129856913489)) (node (node (lf 6420178585566483398790) (lf 138549069316126) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1107989974287311026) (lf 137997836746760) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1827027) (lf 8707836055084459556872) (lf 1827027) (lf 1827027)) (lf 1040507)) (node (node (lf 7896026205551422750854) (lf 138551351017536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575607) (lf 1107970730014720014) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 9002749780780306956310) (lf 1990887) (lf 1990887)) (lf 3162383)) (node (node (lf 57727112224777) (lf 7084333443002902364200) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 10402529318) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 8781623057767711047736) (lf 15906726059) (lf 15906726059)) (lf 3440987))))) (node (node (node (node (node (lf 90117) (lf 3473761) (lf 90117) (lf 90117)) (node (lf 101716168319113) (lf 95668786282536) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679563) (lf 138004279394342) (lf 1679563) (lf 1679563)) (node (lf 68726792478765) (lf 1044942872669454404) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 900812293645844612) (lf 7527028265980833103888) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362412049) (lf 112161863598126) (lf 4362412049) (lf 4362412049)) (node (lf 134704470319301) (lf 1071984265065775208) (lf 134704470319301) (lf 134704470319301)) (lf 7584194641)) (node (node (lf 1140973577) (lf 105564391079976) (lf 1140973577) (lf 1140973577)) (node (lf 1515577) (lf 1062934733338279944) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 1153049057083326472) (lf 2056403) (lf 2056403)) (lf 2072701)) (node (node (lf 156136825323532) (lf 123158724870216) (lf 156136825323532) (lf 156136825323532)) (node (lf 12819292319) (lf 85222083575828) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 1153049058022850582) (lf 7852597349) (lf 7852597349)) (lf 3195157))) (node (node (node (lf 4630585349) (lf 3244397) (lf 4630585349) (lf 4630585349)) (node (lf 15772016811) (lf 109962437656616) (lf 15772016811) (lf 15772016811)) (node (lf 130306960629957) (lf 1130531062167699512) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823917) (lf 1108013059601662032) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 42334217707533) (lf 7895990169053459496976) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282388627) (lf 117659958689846) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1108016360619688046) (lf 1761367) (lf 1761367)) (lf 16443662547)) (node (node (lf 10134659219) (lf 123156845821996) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751533025017898) (lf 85221546704908) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101305037) (lf 1062926485121794060) (lf 15101305037) (lf 15101305037)) (lf 9445881521099734106302)) (node (node (lf 15033680016) (lf 139652204838996) (lf 15033680016) (lf 15033680016)) (node (lf 11953940565910847266820) (lf 1130493676490096662) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16443547845) (lf 882795692287361060) (lf 16443547845) (lf 16443547845)) (lf 3326245))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 95669054717996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843418185) (lf 1130534361507938372) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438324271) (lf 9076870070726705397868) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 918828891447050372) (lf 7822338300747308433424) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573477) (lf 131955086458956) (lf 134702322573477) (lf 134702322573477)) (node (lf 16577716439) (lf 738665111048454152) (lf 16577716439) (lf 16577716439)) (lf 139104664330421)) (node (node (lf 98966046916740) (lf 139649654702126) (lf 98966046916740) (lf 98966046916740)) (node (lf 9224227824150015983770) (lf 1098963530625744908) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827031) (lf 1153011674090078222) (lf 1827031) (lf 1827031)) (lf 1157564759124213952)) (node (node (lf 810742502202318980) (lf 6420223629252828135454) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1892553) (lf 1130538756467507222) (lf 1892553) (lf 1892553)) (node (lf 2023655) (lf 9003056033251550101540) (lf 2023655) (lf 2023655)) (lf 3309881))) (node (node (node (lf 40134926016521) (lf 95667175669776) (lf 40134926016521) (lf 40134926016521)) (node (lf 1071961176664260750) (lf 9372080991117006307372) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430150867) (lf 138005084799056) (lf 14430150867) (lf 14430150867)) (lf 140203773485231)) (node (node (lf 9731956871) (lf 95668115193886) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508531) (lf 698140414741495816) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311374647496) (lf 7969876220142187741192) (lf 119311374647496) (lf 119311374647496)) (lf 140204310323415)) (node (node (lf 118208171532435) (lf 131953610063926) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091053) (lf 137998239399950) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 828743700665794580) (lf 843877) (lf 843877)) (lf 3547567)) (node (node (lf 3825541159) (lf 6715389554328785485864) (lf 3825541159) (lf 3825541159)) (node (lf 48933703852041) (lf 1071946881670430756) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789159081) (lf 140753058463782) (lf 132506789159081) (lf 132506789159081)) (lf 3293515)))) (node (node (node (node (lf 1161938600137375748) (lf 3162467) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 101166412497032) (lf 7822230227550390878248) (lf 101166412497032) (lf 101166412497032)) (node (lf 1663115) (lf 138004682096678) (lf 1663115) (lf 1663115)) (node (lf 68726792429645) (lf 8707836088069808390212) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1006739467) (lf 6420241635954756255760) (lf 1006739467) (lf 1006739467)) (node (lf 11215908652483279650832) (lf 8855446057362144362542) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 134704738771141) (lf 140753058881640) (lf 134704738771141) (lf 134704738771141)) (lf 141303419363561)) (node (node (lf 5435957261) (lf 131952670539816) (lf 5435957261) (lf 5435957261)) (node (lf 1405154423445291048) (lf 1098963530357309448) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 9224371956932425629850) (lf 1152999579327774732) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304224719069)) (node (node (lf 1288063580368977934) (lf 139651399532616) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 17114325151) (lf 85222083919892) (lf 17114325151) (lf 17114325151)) (node (lf 7315693637) (lf 1153056754604359702) (lf 7315693637) (lf 7315693637)) (lf 3375389))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 3020201997) (lf 8855355982071061905448) (lf 3020201997) (lf 3020201997)) (node (lf 990904631520952460) (lf 1130537659237564472) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127590605) (lf 140753326932048) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81000834017446539126980612) (lf 9371756716550672252944) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 131954281152576) (lf 1482805) (lf 1482805)) (node (lf 12618104422856315822162) (lf 140754334679156) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 16309182643)) (node (node (lf 14161207443) (lf 139649520484396) (lf 14161207443) (lf 14161207443)) (node (lf 1548443) (lf 882790748511567884) (lf 1548443) (lf 1548443)) (node (lf 16980353229) (lf 9076861010750892507148) (lf 16980353229) (lf 16980353229)) (lf 141304359002353)) (node (node (lf 1351717) (lf 139652339056726) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 882790749182656534) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 9076680879959936892964) (lf 1892455) (lf 1892455)) (lf 3260711))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 9297969755648862617644) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 1130538759554515012) (lf 62128917192777) (lf 62128917192777)) (lf 13503584177088541540398)) (node (node (lf 25840603750411) (lf 116557896908816) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973625493) (lf 9372081013107238862932) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1153011673687425032) (lf 1777753) (lf 1777753)) (lf 1135041812513849524)) (node (node (lf 954862087049461892) (lf 117659824472116) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 532541) (lf 140754333827084) (lf 532541) (lf 532541)) (node (lf 1826975) (lf 9076626824669780443150) (lf 1826975) (lf 1826975)) (lf 3187075)) (node (node (lf 30239724216359) (lf 9297933719155262193694) (lf 30239724216359) (lf 30239724216359)) (node (lf 1892567) (lf 137999715450916) (lf 1892567) (lf 1892567)) (node (lf 62129453998121) (lf 101160438923302) (lf 62129453998121) (lf 62129453998121)) (lf 3350935))) (node (node (node (lf 9740205152083120300038) (lf 109960827043856) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7583686701) (lf 100067235512366) (lf 7583686701) (lf 7583686701)) (node (lf 14430134419) (lf 17181925456) (lf 14430134419) (lf 14430134419)) (lf 16040911023)) (node (node (lf 96217938911371) (lf 109961766567966) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633159703) (lf 85221278269448) (lf 65424633159703) (lf 65424633159703)) (node (lf 778315) (lf 972852292208951304) (lf 778315) (lf 778315)) (lf 1144050111280365782)) (node (node (lf 118209782210711) (lf 109964048269376) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592287) (lf 1130531059349127182) (lf 4362592287) (lf 4362592287)) (node (lf 942183) (lf 9076861015148939018260) (lf 942183) (lf 942183)) (lf 3227913)) (node (node (lf 57728185999399) (lf 7822194198753371848744) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638012101) (lf 1130538757407031332) (lf 15638012101) (lf 15638012101)) (node (lf 1049465172316979368) (lf 8560172056890246201400) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3162451)))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 1138823) (lf 1138823)) (node (lf 127555698237576) (lf 100066832859176) (lf 127555698237576) (lf 127555698237576)) (node (lf 59928551710733) (lf 17181138982) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091627) (lf 9076861041537218084932) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476770955) (lf 7822194185559232315408) (lf 11476770955) (lf 11476770955)) (node (lf 11216124835161132302352) (lf 8855355988668131672116) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 121510330671253) (lf 1099008061853302892) (lf 121510330671253) (lf 121510330671253)) (lf 132507124990184)) (node (node (lf 9731956877) (lf 95669054717996) (lf 9731956877) (lf 9731956877)) (node (lf 101717107974313) (lf 140747891343368) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389402717) (lf 7969732107153134878732) (lf 8389402717) (lf 8389402717)) (lf 9445872513899808129212)) (node (node (lf 10671546511) (lf 131955086458956) (lf 10671546511) (lf 10671546511)) (node (lf 17248559295) (lf 1062934734143586324) (lf 17248559295) (lf 17248559295)) (node (lf 6778560549) (lf 972867685371396132) (lf 6778560549) (lf 6778560549)) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3195253) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238057828838834188) (lf 123156577386536) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062970472097415308) (lf 138001863278660) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298240007368016167116) (lf 8781695132953935151192) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 95117487743109) (lf 7379562399781945344016) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987412501) (lf 9371864833728054919240) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441748119) (lf 630578719991365640) (lf 119311441748119) (lf 119311441748119)) (lf 13724936101522781667380)) (node (node (lf 3556941843) (lf 109962840309806) (lf 3556941843) (lf 3556941843)) (node (lf 1564827) (lf 972862741059141644) (lf 1564827) (lf 1564827)) (node (lf 8523620447) (lf 738668406764765198) (lf 8523620447) (lf 8523620447)) (lf 141304358904001)) (node (node (lf 99517413531813) (lf 139653010145376) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747289221) (lf 1130522263792844822) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986864231) (lf 1071946878650286116) (lf 7986864231) (lf 7986864231)) (lf 3178801))) (node (node (node (lf 2617434119) (lf 3359103) (lf 2617434119) (lf 2617434119)) (node (lf 7449468943) (lf 7822320301741961707564) (lf 7449468943) (lf 7449468943)) (node (lf 12396716473473078755400) (lf 138003205521488) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 132507192090799)) (node (node (lf 9961448974183116652550) (lf 123154966773776) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 6936804533563976614036) (lf 9372081028500401651824) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1549291054346977364) (lf 1044909887320277000) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 2023543)) (node (node (lf 47830836371475) (lf 138550545711156) (lf 47830836371475) (lf 47830836371475)) (node (lf 499757) (lf 1130493675953225742) (lf 499757) (lf 499757)) (node (lf 1585320401457348688) (lf 1062927584633421838) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260675)) (node (node (lf 10847144912193109426215) (lf 109961766567966) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1646665) (lf 90170356006948) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 140749836845094) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3522881))) (node (node (node (lf 110512261111943) (lf 131951059927056) (lf 110512261111943) (lf 110512261111943)) (node (lf 4362461201) (lf 7527172397661583638574) (lf 4362461201) (lf 4362461201)) (node (lf 64327135158293) (lf 1130533263338471512) (lf 64327135158293) (lf 64327135158293)) (lf 62129856946281)) (node (node (lf 10671480967) (lf 123155906297886) (lf 10671480967) (lf 10671480967)) (node (lf 135802102669463) (lf 882790748243132424) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810635) (lf 1107960283043332104) (lf 1810635) (lf 1810635)) (lf 1144050110474928310)) (node (node (lf 963870386419851410) (lf 123158187999296) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228243487) (lf 1130534357884059662) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 738672807629848598) (lf 1925349) (lf 1925349)) (lf 3178765)) (node (node (lf 7046766629) (lf 9371720700947792756776) (lf 7046766629) (lf 7046766629)) (node (lf 15638012041) (lf 138001057775654) (lf 15638012041) (lf 15638012041)) (node (lf 7449960523) (lf 140749837041720) (lf 7449960523) (lf 7449960523)) (lf 3342681)))) (node (node (node (node (lf 1089541) (lf 3260777) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 9371810772940340330536) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 101165472284728) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 1098997064119550032) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1155085) (lf 7084333429808762830864) (lf 1155085) (lf 1155085)) (node (lf 11289920813158069854226) (lf 139650057355316) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 9003002018649834406036) (lf 1130538762238869612) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1990771)) (node (node (lf 1204243) (lf 109962706092076) (lf 1204243) (lf 1204243)) (node (lf 101717040857256) (lf 1130484879725854732) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389369933) (lf 1153022669072302092) (lf 8389369933) (lf 8389369933)) (lf 14093884496544365527102)) (node (node (lf 15100797073) (lf 117661971955796) (lf 15100797073) (lf 15100797073)) (node (lf 1613893) (lf 1130537656821645332) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 140748494520356) (lf 15638241445) (lf 15638241445)) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884133) (lf 7084333445201925619756) (lf 130304812884133) (lf 130304812884133)) (node (lf 1826959) (lf 1130531062973005892) (lf 1826959) (lf 1826959)) (node (lf 9298226494919463764140) (lf 1153056759033544792) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 774698310208405636) (lf 7527172381168909221904) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64324987297813) (lf 8855392030659290234956) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384919) (lf 7969633025762309292040) (lf 14564384919) (lf 14564384919)) (lf 139104664576181)) (node (node (lf 5704687637) (lf 123156980039726) (lf 5704687637) (lf 5704687637)) (node (lf 2056371) (lf 1062934733606715404) (lf 2056371) (lf 2056371)) (node (lf 8523603999) (lf 8560027918612425900046) (lf 8523603999) (lf 8523603999)) (lf 141304224555201)) (node (node (lf 125906229469349) (lf 2064508) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026932878649892996) (lf 1130533258909286422) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16577798375) (lf 8560262117887677497380) (lf 16577798375) (lf 16577798375)) (lf 3195187))) (node (node (node (lf 10134610055) (lf 3539327) (lf 10134610055) (lf 10134610055)) (node (lf 130854635823274) (lf 112161729380396) (lf 130854635823274) (lf 130854635823274)) (node (lf 101553901350691461164236816) (lf 138004547862608) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 17114734831)) (node (node (lf 96216999387275) (lf 139647641436176) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857884217955877012) (lf 1130480481410842632) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441764553) (lf 7969822176946659196936) (lf 119311441764553) (lf 119311441764553)) (lf 13798700558169410289718)) (node (node (lf 10256777031044682629126) (lf 112162400469046) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559213) (lf 1130504671069667342) (lf 12953559213) (lf 12953559213)) (node (lf 17248821471) (lf 9076861011850404134926) (lf 17248821471) (lf 17248821471)) (lf 3350935)) (node (node (lf 1384489) (lf 138549069316126) (lf 1384489) (lf 1384489)) (node (lf 57730333745221) (lf 1044925283906158628) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789404841) (lf 17180524582) (lf 132506789404841) (lf 132506789404841)) (lf 3227973))) (node (node (node (lf 110512261177481) (lf 7526983229984559317008) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583670313) (lf 9298059828740921819182) (lf 7583670313) (lf 7583670313)) (node (lf 64327135043605) (lf 1130538760896692312) (lf 64327135043605) (lf 64327135043605)) (lf 7584211049)) (node (node (lf 1187857) (lf 139648580960286) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 972862740790706184) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 1153040260990173192) (lf 1827019) (lf 1827019)) (lf 2072827)) (node (node (lf 1302683) (lf 139650862661696) (lf 1302683) (lf 1302683)) (node (lf 12953575599) (lf 1130538755930636302) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 1153029266813255702) (lf 1990891) (lf 1990891)) (lf 3211535)) (node (node (lf 3825541129) (lf 7379481348182792060968) (lf 3825541129) (lf 3825541129)) (node (lf 128107668906121) (lf 16844980262) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 1153040264211398712) (lf 16040943787) (lf 16040943787)) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (node (lf 128105521160357) (lf 9371729708147047514152) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772262603) (lf 129752774836262) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 1107993268392165444) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 900812294115631238) (lf 7822176171160722800656) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 7583834153) (lf 8855392014166615818286) (lf 7583834153) (lf 7583834153)) (node (lf 117112149942421) (lf 1130534363923857512) (lf 117112149942421) (lf 117112149942421)) (lf 7584161873)) (node (node (lf 44531361898505) (lf 109962437656616) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953558581) (lf 1130533257969762312) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 9076861008551869251592) (lf 1728667) (lf 1728667)) (lf 14020088513050675216444)) (node (node (lf 156136825651220) (lf 131954818023496) (lf 156136825651220) (lf 156136825651220)) (node (lf 17114325175) (lf 137998641709076) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 9076861016248450646038) (lf 7047258181) (lf 7047258181)) (lf 3277077))) (node (node (node (lf 1409392645) (lf 3309933) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981860438154) (lf 9298059825442386935848) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 121509793800333) (lf 1062950677531951160) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091597) (lf 140753058463824) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3020005381) (lf 9297942718657935556624) (lf 3020005381) (lf 3020005381)) (node (lf 16308953267) (lf 123157516910646) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254355) (lf 1130538762373087342) (lf 65426915254355) (lf 65426915254355)) (lf 16443662515)) (node (node (lf 12013707411) (lf 131952938975276) (lf 12013707411) (lf 12013707411)) (node (lf 1564861) (lf 137998104838156) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 140746884251660) (lf 16980386013) (lf 16980386013)) (lf 9445881521099733975230)) (node (node (lf 15033958558) (lf 131955757547606) (lf 15033958558) (lf 15033958558)) (node (lf 11953940565911115702276) (lf 85222217793558) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16443547813) (lf 7969876235535350530084) (lf 16443547813) (lf 16443547813)) (lf 3162407))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062952877763674252) (lf 9297942734051098345516) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62128917192781) (lf 1098986071620747332) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438291503) (lf 9076897092324469669996) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918828891648401540) (lf 8855355968876922372112) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702322573461) (lf 138552156323916) (lf 134702322573461) (lf 134702322573461)) (node (lf 14967038103) (lf 7969732104954111623176) (lf 14967038103) (lf 14967038103)) (lf 134705544077493)) (node (node (lf 116558232961156) (lf 100067638165556) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548349) (lf 1130537656284774412) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 78070694592526) (lf 17114587351) (lf 17114587351)) (lf 1157564758318907584)) (node (node (lf 1026915284316102788) (lf 92369580261406) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1646727) (lf 140747891458070) (lf 1646727) (lf 1646727)) (node (lf 1908841) (lf 9076843009546522525732) (lf 1908841) (lf 1908841)) (lf 3359035))) (node (node (node (lf 9740061023700435124228) (lf 98965710602256) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154485289) (lf 98967723868206) (lf 3154485289) (lf 3154485289)) (node (lf 16309199059) (lf 135250333057104) (lf 16309199059) (lf 16309199059)) (lf 16040943791)) (node (node (lf 96217938927759) (lf 98966650126366) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772698647) (lf 1130485978969063432) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866687688) (lf 8560172030501967134728) (lf 123159866687688) (lf 123159866687688)) (lf 140204310323383)) (node (node (lf 118209782145171) (lf 1490998) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 972862741193359374) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 972858889278717972) (lf 876645) (lf 876645)) (lf 3383707)) (node (node (lf 2751782921) (lf 7084324435803647606824) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874249) (lf 1130534359360454692) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461640) (lf 1108015258624950310) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457357)))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 1106053) (lf 1106053)) (node (lf 127555698237604) (lf 98967321215016) (lf 127555698237604) (lf 127555698237604)) (node (lf 15772246155) (lf 134150821412902) (lf 15772246155) (lf 15772246155)) (node (lf 68726792429613) (lf 1153040265016705092) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2885804043) (lf 7084324422609508073488) (lf 2885804043) (lf 2885804043)) (node (lf 11216124835161132335144) (lf 131953073193006) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 119311307415701) (lf 140754334580840) (lf 119311307415701) (lf 119311307415701)) (lf 141303419347177)) (node (node (lf 5435957257) (lf 1376296) (lf 5435957257) (lf 5435957257)) (node (lf 1405158271937331240) (lf 1130537656016338952) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1810525) (lf 738667307253137420) (lf 1810525) (lf 1810525)) (lf 9445872513900345131228)) (node (node (lf 1288081172555022350) (lf 116561923440716) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1581121) (lf 137998642053140) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 828752495148056612) (lf 7315693605) (lf 7315693605)) (lf 3391773))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (node (lf 7315234853) (lf 116559507521576) (lf 7315234853) (lf 7315234853)) (node (lf 1062962225558880396) (lf 1130538758749208632) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127590573) (lf 140753461166160) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95117487743115) (lf 7527091316375616405520) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638579237) (lf 7822338331533634011208) (lf 31339638579237) (lf 31339638579237)) (node (lf 12617996333166656897046) (lf 140753998405750) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 9224480056519836713138)) (node (node (lf 14161436819) (lf 98967723868206) (lf 14161436819) (lf 14161436819)) (node (lf 2056381) (lf 1130511268005314572) (lf 2056381) (lf 2056381)) (node (lf 1135030266232471756) (lf 1153052355886694412) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 141304359002337)) (node (node (lf 10773132750418941878276) (lf 131956428636256) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 125908377215173) (lf 1130511268676403222) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 972867685371740196) (lf 7449944167) (lf 7449944167)) (lf 3309863))) (node (node (node (lf 2617319431) (lf 3473789) (lf 2617319431) (lf 2617319431)) (node (lf 7449468971) (lf 100067101294636) (lf 7449468971) (lf 7449468971)) (node (lf 53331750363153) (lf 140750642962500) (lf 53331750363153) (lf 53331750363153)) (lf 13503584176538450182190)) (node (node (lf 25840603750407) (lf 9371900831738748370960) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702591025317) (lf 138552827412566) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348821) (lf 828737101985267720) (lf 53332287348821) (lf 53332287348821)) (lf 1103514964915290292)) (node (node (lf 116560313360516) (lf 123157382692916) (lf 116560313360516) (lf 116560313360516)) (node (lf 8389140541) (lf 698140415144149006) (lf 8389140541) (lf 8389140541)) (node (lf 17114587295) (lf 1153022669206519822) (lf 17114587295) (lf 17114587295)) (lf 3195139)) (node (node (lf 30239321546759) (lf 7379481342685233922078) (lf 30239321546759) (lf 30239321546759)) (node (lf 1761415) (lf 1130504672546062372) (lf 1761415) (lf 1761415)) (node (lf 13282160193960349040712) (lf 972878680487821350) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375425))) (node (node (node (lf 9740205152083120300036) (lf 112159850332176) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 4362461225) (lf 9297978763947629002798) (lf 4362461225) (lf 4362461225)) (node (lf 16309182611) (lf 1044953871208480856) (lf 16309182611) (lf 16309182611)) (lf 17114718383)) (node (node (lf 10671480971) (lf 112160789856286) (lf 10671480971) (lf 10671480971)) (node (lf 135802102669491) (lf 137997836402696) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765696389844770111562) (lf 1044909887320621064) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 1144050111280365750)) (node (node (lf 118209782145159) (lf 112163071557696) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523358271) (lf 1062934733740933134) (lf 8523358271) (lf 8523358271)) (node (lf 942187) (lf 1153055654958497812) (lf 942187) (lf 942187)) (lf 3260681)) (node (node (lf 57727112241161) (lf 7895981175048344272936) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490495625) (lf 140748495478820) (lf 13490495625) (lf 13490495625)) (node (lf 1080992019110232232) (lf 1153029269094957112) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (node (lf 1044936279962452104) (lf 7379562412976084877352) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928820162629) (lf 17181925414) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 1044953867785797712) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624254603) (lf 94567664025616) (lf 13624254603) (lf 13624254603)) (node (lf 11216124835160998084624) (lf 9298077846437966217268) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 134704470204565) (lf 1130537662727225452) (lf 134704470204565) (lf 134704470204565)) (lf 140753663541484)) (node (node (lf 9731956873) (lf 98967589650476) (lf 9731956873) (lf 9731956873)) (node (lf 106115288719529) (lf 140754333794312) (lf 106115288719529) (lf 106115288719529)) (node (lf 794717) (lf 8560027917512914272268) (lf 794717) (lf 794717)) (lf 9335178535360133824700)) (node (node (lf 14966579351) (lf 1671244) (lf 14966579351) (lf 14966579351)) (node (lf 17248559293) (lf 1130533258775068692) (lf 17248559293) (lf 17248559293)) (node (lf 15906709733) (lf 1044925280483065892) (lf 15906709733) (lf 15906709733)) (lf 3359007))) (node (node (node (lf 11074084997) (lf 3277173) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 131952670539816) (lf 95119232770189) (lf 95119232770189)) (node (lf 1958091) (lf 972885282054144068) (lf 1958091) (lf 1958091)) (node (lf 9298240007368016167084) (lf 1153049062452035672) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112709673787525) (lf 7822284257551779889168) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638464533) (lf 116561655005256) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967054551) (lf 7969624018563054534664) (lf 14967054551) (lf 14967054551)) (lf 13724904574675183108148)) (node (node (lf 5704425491) (lf 112161863598126) (lf 5704425491) (lf 5704425491)) (node (lf 2056383) (lf 1130522263121756172) (lf 2056383) (lf 2056383)) (node (lf 6510338079) (lf 7231862345302922264590) (lf 6510338079) (lf 6510338079)) (lf 141304358772929)) (node (node (lf 95119098552453) (lf 1966192) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377182341) (lf 1044920335768289302) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927719) (lf 1098968476817162276) (lf 7449927719) (lf 7449927719)) (lf 3211569))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810447) (lf 8855337969871575646252) (lf 61026049810447) (lf 61026049810447)) (node (lf 12396716465226405969936) (lf 127553751547984) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 140203907735783)) (node (node (lf 9961448981879765196810) (lf 131951059927056) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 9002857885867424759972) (lf 85221547401228) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549287205854937160) (lf 140746615472136) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 69826975260759)) (node (node (lf 47830836371463) (lf 139650057355316) (lf 47830836371463) (lf 47830836371463)) (node (lf 8389107757) (lf 85221680922638) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457315920) (lf 1071934784022380558) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293443)) (node (node (lf 10847144907794660253702) (lf 112160789856286) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 48933703852101) (lf 137999715794980) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282160193960348811304) (lf 118753162035238) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3547567))) (node (node (node (lf 92918464454789) (lf 1179664) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583834159) (lf 7822320302841473335342) (lf 7583834159) (lf 7583834159)) (node (lf 64327403610181) (lf 1071975468972752984) (lf 64327403610181) (lf 64327403610181)) (lf 62129856946257)) (node (node (lf 11745222791) (lf 131951999451166) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418967) (lf 1130511267736879112) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056413) (lf 140746615816200) (lf 2056413) (lf 2056413)) (lf 9372058511608756486326)) (node (node (lf 963870385950048390) (lf 131954281152576) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341871) (lf 1098963530759962638) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 8560027923010472411158) (lf 1990885) (lf 1990885)) (lf 3195149)) (node (node (lf 31338833158153) (lf 6641611585233067819048) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906181) (lf 107762541953062) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 8560262128882793775160) (lf 16040960235) (lf 16040960235)) (lf 3359067)))) (node (node (node (node (lf 872488965) (lf 3309929) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 7527172394363048755240) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 138001057972280) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 140751984590928) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5167489035) (lf 7379481334988652527632) (lf 5167489035) (lf 5167489035)) (node (lf 12282405043) (lf 9372080995515052818484) (lf 12282405043) (lf 12282405043)) (node (lf 9002984002601856041108) (lf 140754334613612) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986913395)) (node (node (lf 1543675923) (lf 112161729380396) (lf 1543675923) (lf 1543675923)) (node (lf 105565532897448) (lf 698140415009931276) (lf 105565532897448) (lf 105565532897448)) (node (lf 761933) (lf 7969876222341210996748) (lf 761933) (lf 761933)) (lf 141304358953199)) (node (node (lf 15101075615) (lf 131955623329876) (lf 15101075615) (lf 15101075615)) (node (lf 11953940565911115726917) (lf 140747891441684) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16443613413) (lf 828752496758816804) (lf 16443613413) (lf 16443613413)) (lf 3195173))) (node (node (node (lf 13221601413) (lf 3277175) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 7379481350381815316524) (lf 130303739076749) (lf 130303739076749)) (node (lf 1958031) (lf 1062957274601717828) (lf 1958031) (lf 1958031)) (node (lf 9298240007367613317292) (lf 8781713156148537688168) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918813498284261508) (lf 8855337954478412857360) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973740197) (lf 116561923440716) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 1152999579059339272) (lf 135804250415255) (lf 135804250415255)) (lf 134706483601589)) (node (node (lf 10182981059645083369476) (lf 131953073193006) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1400987) (lf 1130533258238197772) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 8781388847497343172622) (lf 15101321431) (lf 15101321431)) (lf 141303419248833)) (node (node (lf 99517413499013) (lf 2080894) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276696404100) (lf 1071941933532561430) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1908967) (lf 1153040262869221412) (lf 1908967) (lf 1908967)) (lf 3277107))) (node (node (node (lf 1171591) (lf 86871082516496) (lf 1171591) (lf 1171591)) (node (lf 130853629149326) (lf 9298077842039919706156) (lf 130853629149326) (lf 130853629149326)) (node (lf 1728595) (lf 130852286480464) (lf 1728595) (lf 1728595)) (lf 140203907735727)) (node (node (lf 9731956875) (lf 9372080975723843518480) (lf 9731956875) (lf 9731956875)) (node (lf 9002857885867424645268) (lf 698136016694919176) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509769) (lf 8560117987306438590472) (lf 123709622509769) (lf 123709622509769)) (lf 140204310421719)) (node (node (lf 10256777044238822162438) (lf 116560447045686) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980123837) (lf 882790748645785614) (lf 16980123837) (lf 16980123837)) (node (lf 15101305049) (lf 738671705299648532) (lf 15101305049) (lf 15101305049)) (lf 3416479)) (node (node (lf 2751782949) (lf 139648580960286) (lf 2751782949) (lf 2751782949)) (node (lf 48933166948361) (lf 1130531060825522212) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608430249) (lf 1044953867785797670) (lf 128108608430249) (lf 128108608430249)) (lf 3260741))) (node (node (node (lf 756683911430455428) (lf 6346436645261274316816) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4362444817) (lf 9371846805035894243374) (lf 4362444817) (lf 4362444817)) (node (lf 119311307530437) (lf 140754334449752) (lf 119311307530437) (lf 119311307530437)) (lf 7584211025)) (node (node (lf 9346855575561) (lf 94569274638376) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107986675685277846) (lf 1130522262853320712) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 2056415) (lf 8707908112678497615880) (lf 2056415) (lf 2056415)) (lf 2089211)) (node (node (lf 1269907) (lf 112163608428616) (lf 1269907) (lf 1269907)) (node (lf 12953575583) (lf 140754333843470) (lf 12953575583) (lf 12953575583)) (node (lf 133056612319460) (lf 972859988790345750) (lf 133056612319460) (lf 133056612319460)) (lf 3244303)) (node (node (lf 7046897705) (lf 7527055300772736909352) (lf 7046897705) (lf 7046897705)) (node (lf 1044953874296242312) (lf 118757658394662) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9224444023324234301610) (lf 1153049060304551992) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375457))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 128104447385737) (lf 6715425583125804515368) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 138004547862566) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930605) (lf 140750642348100) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 900812294115631236) (lf 8855193839290336739344) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7583637521) (lf 117659421818926) (lf 7583637521) (lf 7583637521)) (node (lf 134705007239381) (lf 1130537662458789992) (lf 134705007239381) (lf 134705007239381)) (lf 132507192107241)) (node (node (lf 5435957263) (lf 112161460944936) (lf 5435957263) (lf 5435957263)) (node (lf 35737953558569) (lf 1071941932593037320) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056395) (lf 6051171644292049518604) (lf 2056395) (lf 2056395)) (lf 14020088513050138345532)) (node (node (lf 156136825651212) (lf 1638472) (lf 156136825651212) (lf 156136825651212)) (node (lf 12819226783) (lf 1130504671472320532) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 1153052356557783062) (lf 7047258149) (lf 7047258149)) (lf 3162391))) (node (node (node (lf 2483134469) (lf 3162479) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 9371846801737359360040) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1130533261190987832) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091565) (lf 1071986461069115472) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5167489029) (lf 7084360451406527102992) (lf 5167489029) (lf 5167489029)) (node (lf 16308920467) (lf 109964048269376) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254295) (lf 140754334629998) (lf 65426915254295) (lf 65426915254295)) (lf 16577880275)) (node (node (lf 14161191059) (lf 1409068) (lf 14161191059) (lf 14161191059)) (node (lf 1548467) (lf 828747552983023628) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 8707836057283482812428) (lf 14832804045) (lf 14832804045)) (lf 9445881521099197104318)) (node (node (lf 123158188507280) (lf 1753174) (lf 123158188507280) (lf 123158188507280)) (node (lf 117111747322053) (lf 137998775926806) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 8560172045895129923620) (lf 15369543845) (lf 15369543845)) (lf 3211559))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 7527082324569524437036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395921) (lf 1130537660042870852) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503521126143666995246) (lf 1153056760375722092) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1171471) (lf 112159850332176) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 138552693194836) (lf 103916265447589) (lf 103916265447589)) (node (lf 16577650839) (lf 8560027915313891016712) (lf 16577650839) (lf 16577650839)) (lf 1135041812513980628)) (node (node (lf 116560313360530) (lf 105565196386356) (lf 116560313360530) (lf 116560313360530)) (node (lf 4362575925) (lf 1107970729880502284) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 140747018125326) (lf 14967038111) (lf 14967038111)) (lf 1157563658807279808)) (node (node (lf 1026919682362613892) (lf 9371702681051725103134) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15503909065) (lf 140754333909014) (lf 15503909065) (lf 15503909065)) (node (lf 62129454227529) (lf 1153049058962374692) (lf 62129454227529) (lf 62129454227529)) (lf 3391803))) (node (node (node (lf 79791760605864921497911300) (lf 100065222246416) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4362461229) (lf 7379517380278345973806) (lf 4362461229) (lf 4362461229)) (node (lf 14295916691) (lf 138005219033168) (lf 14295916691) (lf 14295916691)) (lf 17114718439)) (node (node (lf 10671497359) (lf 100066161770526) (lf 10671497359) (lf 10671497359)) (node (lf 65424767508519) (lf 738675560167014408) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159866671304) (lf 9076680864566774104072) (lf 123159866671304) (lf 123159866671304)) (lf 140204310192311)) (node (node (lf 100615985488007) (lf 138550679928886) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592311) (lf 1130522263255973902) (lf 4362592311) (lf 4362592311)) (node (lf 942181) (lf 140747421122580) (lf 942181) (lf 942181)) (lf 3178761)) (node (node (lf 7046766631) (lf 7379472340983537303592) (lf 7046766631) (lf 7046766631)) (node (lf 57730333745161) (lf 1130537657895387172) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110461608) (lf 882806687403638840) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3178833)))) (node (node (node (node (lf 1138821) (lf 3228003) (lf 1138821) (lf 1138821)) (node (lf 127554691563656) (lf 7379517376979811090472) (lf 127554691563656) (lf 127554691563656)) (node (lf 1679437) (lf 138005084799014) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 9076843027138708570180) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5033287691) (lf 7379472327789397770256) (lf 5033287691) (lf 5033287691)) (node (lf 11216124825265393434640) (lf 139649654702126) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 134704738771093) (lf 1071986464089030764) (lf 134704738771093) (lf 134704738771093)) (lf 1153054011731837160)) (node (node (lf 10035389073414974177288) (lf 138549740404776) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1405158271937314856) (lf 1107970729612066824) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 6510321749) (lf 7231862344203410636812) (lf 6510321749) (lf 6510321749)) (lf 9445872513900345131196)) (node (node (lf 1288081174635470870) (lf 117661435084876) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362592313) (lf 1044920335634071572) (lf 4362592313) (lf 4362592313)) (node (lf 7852564549) (lf 882795691481808932) (lf 7852564549) (lf 7852564549)) (lf 3473693))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (node (lf 7315234829) (lf 9298113868637915480104) (lf 7315234829) (lf 7315234829)) (node (lf 1062970472097464460) (lf 140754334187576) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307497500845) (lf 140753998102608) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112709673787531) (lf 7822239221555506102288) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638579221) (lf 8855355999663247949896) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564384979) (lf 140754334695542) (lf 14564384979) (lf 14564384979)) (lf 2007157)) (node (node (lf 7748434236364146507923) (lf 100067235512366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 85221547048972) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 6051198666989325418510) (lf 1826911) (lf 1826911)) (lf 141304359002305)) (node (node (lf 10773348923201055662084) (lf 1835104) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 117111478853765) (lf 85222218137622) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986815079) (lf 1044925280483409956) (lf 7986815079) (lf 7986815079)) (lf 3326247))) (node (node (node (lf 1543626759) (lf 3506557) (lf 1543626759) (lf 1543626759)) (node (lf 3154436111) (lf 9371765739143089799212) (lf 3154436111) (lf 3154436111)) (node (lf 62127843385361) (lf 140754334285892) (lf 62127843385361) (lf 62127843385361)) (lf 140203907735787)) (node (node (lf 81604190059559036492267526) (lf 8855401004873196158992) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702591025301) (lf 9372026976508780085344) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348809) (lf 74772159709192) (lf 53332287348809) (lf 53332287348809)) (lf 9298262528114529304756)) (node (node (lf 1237015) (lf 131953475846196) (lf 1237015) (lf 1237015)) (node (lf 499765) (lf 1130485979371716622) (lf 499765) (lf 499765)) (node (lf 1843297) (lf 972855590743834638) (lf 1843297) (lf 1843297)) (lf 3219847)) (node (node (lf 30239724199943) (lf 95668115193886) (lf 30239724199943) (lf 30239724199943)) (node (lf 1892487) (lf 882795697320525860) (lf 1892487) (lf 1892487)) (node (lf 13282160193960349040680) (lf 1044936275599491110) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408193))) (node (node (node (lf 92918464454791) (lf 116557896908816) (lf 92918464454791) (lf 92918464454791)) (node (lf 3154452497) (lf 7379562416274619760686) (lf 3154452497) (lf 3154452497)) (node (lf 1089988771796639890) (lf 1130531064315183192) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 9372026984762366017710)) (node (node (lf 11745222795) (lf 116558836432926) (lf 11745222795) (lf 11745222795)) (node (lf 105015777091735) (lf 828747552714588168) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827037) (lf 1062924286098538504) (lf 1827037) (lf 1827037)) (lf 1144050111280234678)) (node (node (lf 819742003734659206) (lf 116561118134336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228309023) (lf 1130533258372415502) (lf 4228309023) (lf 4228309023)) (node (lf 1594336947366314084) (lf 738672804811276310) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3293449)) (node (node (lf 3825541157) (lf 8855211866882985787432) (lf 3825541157) (lf 3825541157)) (node (lf 15638143177) (lf 140754334023716) (lf 15638143177) (lf 15638143177)) (node (lf 1080992018976014504) (lf 972878680488017976) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3424599)))) (node (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 8855301938875533361192) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 882806692436803640) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 1062968266563715152) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476787339) (lf 9297933711458680799248) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 116560312827956) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 1108015261108060268) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140753663541480)) (node (node (lf 9731940489) (lf 100067101294636) (lf 9731940489) (lf 9731940489)) (node (lf 106115288703145) (lf 698136016963354636) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389369941) (lf 8781388846397831544844) (lf 8389369941) (lf 8389369941)) (lf 2089087)) (node (node (lf 8191210140077751713934) (lf 138552156323916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559289) (lf 1071941933398343700) (lf 17248559289) (lf 17248559289)) (node (lf 16443580645) (lf 1071946878649942052) (lf 16443580645) (lf 16443580645)) (lf 3408159))) (node (node (node (lf 13221568645) (lf 3309941) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 138549740404776) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663119) (lf 1130522266879852612) (lf 1663119) (lf 1663119)) (node (lf 8855504637150434525356) (lf 9076861052532334362712) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552868493) (lf 8855301925681393827856) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864357) (lf 131954818023496) (lf 64325255864357) (lf 64325255864357)) (node (lf 122610110881943) (lf 1152998479547695112) (lf 122610110881943) (lf 122610110881943)) (lf 13724936101521842143284)) (node (node (lf 3556941829) (lf 116559910174766) (lf 3556941829) (lf 3556941829)) (node (lf 1466539) (lf 1044920335097200652) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 738668409583337486) (lf 8523604055) (lf 8523604055)) (lf 141304224686305)) (node (node (lf 125905692598437) (lf 138554572243056) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276964864197) (lf 1130531059885998102) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7986798631) (lf 1107975676206120996) (lf 7986798631) (lf 7986798631)) (lf 3244337))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 109962706092076) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396716473473078755344) (lf 138004279394384) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 16175194343)) (node (node (lf 9961448981879765196806) (lf 9298239956233342550032) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 9002857885867424759956) (lf 129752774959212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549291054346960968) (lf 7231952413996934955016) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 69826975162455)) (node (node (lf 47832447049751) (lf 105565330604086) (lf 47832447049751) (lf 47832447049751)) (node (lf 1024061) (lf 137998239055886) (lf 1024061) (lf 1024061)) (node (lf 1585320401323098192) (lf 140747018469390) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3318163)) (node (node (lf 10847144912192706764806) (lf 9371909846634584522782) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 57729796874309) (lf 972867689868099620) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960214593576) (lf 127550328799270) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3178821))) (node (node (node (lf 110510650499205) (lf 138548129792016) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583686673) (lf 8855337970971087274030) (lf 7583686673) (lf 7583686673)) (node (lf 48933972254741) (lf 1130534362850115672) (lf 48933972254741) (lf 48933972254741)) (lf 7584211053)) (node (node (lf 11745353871) (lf 1294366) (lf 11745353871) (lf 11745353871)) (node (lf 855785096552530070) (lf 85221278613512) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1810587) (lf 8560262102494514708488) (lf 1810587) (lf 1810587)) (lf 1024123)) (node (node (lf 963870386419851398) (lf 1572928) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8523341855) (lf 1130537656418992142) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 8781388851895389683734) (lf 1925351) (lf 1925351)) (lf 3244301)) (node (node (lf 57728185999397) (lf 6715398561528040243240) (lf 57728185999397) (lf 57728185999397)) (node (lf 119310502109321) (lf 138001863180326) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726091) (lf 8707836081472738623544) (lf 15906726091) (lf 15906726091)) (lf 3391835)))) (node (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 7896107275837910876200) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871749) (lf 1130522266074546232) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091621) (lf 1062977062656868432) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3020038157) (lf 7527055287578597376016) (lf 3020038157) (lf 3020038157)) (node (lf 12148170899) (lf 7896107283534492270646) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 1099009161364930670) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7852679251)) (node (node (lf 3422724115) (lf 116559775957036) (lf 3422724115) (lf 3422724115)) (node (lf 105565532881064) (lf 738675560435449868) (lf 105565532881064) (lf 105565532881064)) (node (lf 1024093) (lf 972854491232206860) (lf 1024093) (lf 1024093)) (lf 141304358953151)) (node (node (lf 15101075601) (lf 1736788) (lf 15101075601) (lf 15101075601)) (node (lf 11953868503918762827780) (lf 140754333892628) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15906676933) (lf 8560118002699601379364) (lf 15906676933) (lf 15906676933)) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3342711) (lf 11074183301) (lf 11074183301)) (node (lf 846771849111306380) (lf 7527055302971760164908) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130856783528078) (lf 1130533261996294212) (lf 130856783528078) (lf 130856783528078)) (node (lf 1957999) (lf 9076861061328427384936) (lf 1957999) (lf 1957999))) (node (node (lf 7527046280383705464964) (lf 109960827043856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973740181) (lf 9298113888429124780108) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577650899) (lf 6051207670890045292552) (lf 16577650899) (lf 16577650899)) (lf 139104664461525)) (node (node (lf 117110136283283) (lf 1425454) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056363) (lf 1071941932861472780) (lf 2056363) (lf 2056363)) (node (lf 1843423) (lf 9002749776382260445198) (lf 1843423) (lf 1843423)) (lf 1157564759124345056)) (node (node (lf 125906229502117) (lf 139654889193596) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276964839556) (lf 1130534358420930582) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16577847527) (lf 8707908128071660404772) (lf 16577847527) (lf 16577847527)) (lf 3178809))) (node (node (node (lf 1237127) (lf 92368640737296) (lf 1237127) (lf 1237127)) (node (lf 1071961176664260750) (lf 9371900847131911159852) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839167571) (lf 138004682096720) (lf 5839167571) (lf 5839167571)) (lf 16175194287)) (node (node (lf 87420906365063) (lf 92369580261406) (lf 87420906365063) (lf 87420906365063)) (node (lf 1499191) (lf 1130481580922486792) (lf 1499191) (lf 1499191)) (node (lf 123709622493385) (lf 1153022668803866632) (lf 123709622493385) (lf 123709622493385)) (lf 140204310421687)) (node (node (lf 10256777044239291965446) (lf 117659958689846) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12685058221) (lf 1130511268139532302) (lf 12685058221) (lf 12685058221)) (node (lf 17248821465) (lf 738671708118220820) (lf 17248821465) (lf 17248821465)) (lf 3449251)) (node (node (lf 22542605918217) (lf 6420241649148895789096) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 1062939682415673380) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 1071975465952673830) (lf 132506789388489) (lf 132506789388489)) (lf 3293509))) (node (node (node (lf 900799099506311300) (lf 7084306408210998558736) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7583834157) (lf 7822338317239982850094) (lf 7583834157) (lf 7583834157)) (node (lf 134704738771155) (lf 1062977065811017832) (lf 134704738771155) (lf 134704738771155)) (lf 62129722695761)) (node (node (lf 1140973581) (lf 95668786282536) (lf 1140973581) (lf 1140973581)) (node (lf 1107989974287310998) (lf 1044920334828765192) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1826971) (lf 8781695088973470040072) (lf 1826971) (lf 1826971)) (lf 2056435)) (node (node (lf 1269899) (lf 116561655005256) (lf 1269899) (lf 1269899)) (node (lf 17114341567) (lf 738675560972320788) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 140747555340310) (lf 1876069) (lf 1876069)) (lf 3293455)) (node (node (lf 7046766601) (lf 7895990182247599030312) (lf 7046766601) (lf 7046766601)) (node (lf 1663051) (lf 138003205521446) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 9076861034940148318264) (lf 1941613) (lf 1941613)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p33682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17941e086ea9faf1e343cb4fd584460d0a7e9c5bd07a21bc41f586a11b463f3c6da4f279e4e1f627e8c2ab02953f3618582ab1f993f3e0118f9e9f9b012c6d68fcd1b46008c1d183a10de611c423b841b1b6e357c68884a70072057408d814a9f9b0fac4c346f380460e8c7cf84711b6a165c3794fcb87d6368a7e4c5bd07de0f4425d84b91ae636dc025806b0ede1fec3d68d910b6e0bac0eb4fc380823f0a7cecf9d1b653f1e13a89b49f8b006c011801f1abe368c24685991f870fd41de4f2d85ca3cb40354fc18d3615ba7dfc68b1b713ef612781d49f771d940c84fb980723bea7dbcf8903a93ed634e86da82b304740ac4fb38abe13927c4cf890f5d3ec610889049f5f003400a848d02893eb608e8d5e9f5713ec21444b78af619ba259c4b70966142a7d4c82f0c8d3e9e2b48fa584a207527d1c6351f4315ec3634f9f8b1e11d41d14f9d8e3a36e278cc3ed1e313e6e15586cc9f33118c2644f97887a36ca7cac47707453e4e27383c109c13e462d1848b1e353e3e01180689f1b00e479d4f8b85d63d7a7c4c7cb103e173a7c3c021003a34427c2c1951e9d3e0e3fd876e9f03015c04142ff8b8601641e842fd85fa0cbc17f4f7f8062044405f4f7d8b2e17aa7bdc04f0116002a7bcc6c7054218f27bbc0351eeb01640414f7382ea05cc00880e700fd3dc617381eb03ae3c7c2ea4f6f819e3db63d48f6b90761df27b4c4bb07a13d9e008800d02dd3d9600681709ec707547b0cf2b00d13d7e2d8805303ad3d7608e82e503ae05743d58e9d90561e2216ec1b902820b6616e832705b11c862a4865b0e4105de1c48e9c82e705dc00a81728da30c244a841c38076070a365c123028518f636885750d9518e631e85730c713d6e2d381c89eb312142854f57812202ea7aac5a30d9104a60b0812905b60c627a9c8e911ca0c144734f5187020bda7a7c12302e13d362b885730cdd3d2e236850a9e931f2c40f4f47804e08c40d74d53824605226a8cd530d0235427a2c09101f102fe04880be9e87048c04880189e831bf437d87428de71a8436646ef8dde15e43794f3f86f63a923e4c3230faa1f2279ec2410492087405e4f3b812202f279cc17f01793cde23286ac906721144194f35843a0062799c2e703ad20d641588349e630a741a14f2f86560cf411f4f2d83ae3cae3e987669e53019c3cec79d1e4f21143b44f2590321ede41d87b69e471744790c1d51e3f1f4c40a4f1d90861eca615c21b04b12e6e61582b517353c6e1fb8f19806e0ef278bc57d0dfe1a9c2854f1587ea1792424c5b90bcd1d76424875d0ffe1542789c4f70a1210aa788c2e7141d3c3e02b807e9e1b21c4433815710b91a8e37f86a29e1716141eb83a08d471a8c2854f09856a161c783c02b03613c162c283db0ba53c0e02982e503aa3c0618587a510861efa77fc21b012e03e277ec6c30e213bee0918144818b15341c587268183030400780c49df3149c1d3842a9def1bf42a286e70e493bd635f86b90af93bce1aa860f0e0d1f4640288070fa11c4e37e837f0a821cd439285bf06ba14943898ef18bea051a777c5410dfa1cd4776c37f0e4d3bae2a88479030905362958712828f1bec38887130d4216742be4087828e00440a64085810e00340424ee980820ee23a7c00b0e9e1d32773c5530e363b9642987fc9dc70e243944ee18b320eda76fc67b0b5a175276ec587035d3b6e25c83d09db3120c248850a9d73000475c4ed7854a0d0a76ac527085d3b4e14e82f89da3064c07c801702e13b3e09181748e531bf439447c190561f02766c04300313b2e231850a9d93167c21183be9d8f149c2854837843608fa3c1c8450f05209e42188268eaf1d5c41b4ec58982142a5b8cb7316e2142a761cebb102d3b062d3804307753afe3fd87de9d7b064c0b7801701f13aee422879c8f471a84378475b8eb61e8a04cc17f01313ae62c285d31d1f3a141d147f190561fc254bc2b9152d1e5674787949d6f170412d4eb58a463a82759c1b500313aa675487949d6318fc12f47658f2a1d943fe85529d5f168431b4ead824605ba755c0f704bd3aa642a87fc9d4f03dc752c21b04bd3a8e29384989d43100c2154e9f9d22154a74ec6fd0a9219b43934e9b8fb61dde41d87768f0b20ac3c248239076208a74cc52308553a5e37d87129d2b21143ec47ed90aa1fb2749c78d0ffd1ec642587b09d2339443ff4e8f90aa211a3afc75f0fdd3a363ef87fb0f413a2e1ad8e749d13086c73547238dfa1c8a743c0010b0a0e842e98e858fb2211440b4e838bea18d2740c21b04b539fe2dd85e48bdf15c437645ed8bda15c42f74e7d8aae213a73dc09b0bfe39d273cc14107661282732c3531cc939de42988469ceb086c1224e5d9cba22f413e8a549ce7101c2854e718df60d8c31887149cb31bdc72c4e6f9cb60e42736c7cf0f1b212c3c64e6b83660d7c11f4e69857a3982733c1310d5e126a732c51f0c0e1c1a731c29d1cc3086c1af83429cbf147c0c24e5d84fe0a244474e5b9ca21f3a72cc51f0e09395e2cb85e49cab168c1de480b8f361f4e42187a48ec71d8c3e9474b8e96202c2b74e5388c6126a728c84b1091393e42a87949c9b21643ccc8070f31214e42a88529c97026c122479186be09023b0c85310aa1f322abc7610f21155628a834b030913a62ab84e90aa939262fe833d0a15) (ReplayFast.packedGroup 6 0x1ecc81981151f993e7602083bd0776124c824464d9b2236746618ff700be01746b982e520a2193417e89648c9b01ac6d785991b460f746d685951b6215d46ce8d731b220b9469b81e9009a16f425c86eb0e2e3e742da82570be2075c81e864ca0a336bc2de806b07a641427fbcd911b3a330c6d785bd00d60f4c1e884a31fb6414c6da8ff71b6e3b6c6d683dd1b46082c7fa4ff783d201342db8ff6a0a701ac1e98daf0b7a165c828c20b0bd53b9e2998ee6a0234044688504fa0862a5a3eccdaf00d60f4c2de85eb0b2e36d46ce90431abe0b643ec504d89a2267a7ddc5351f7540b6345868d2059412e15c8f009043211441050498806142a823c58f08f61ad2780c1e905ce3c043e1504581a640064218778905320ec4144d53845e162c20d8fc88fbf01ac1e98daf0bda19c42f5857f0b2a36c4117841b20021f7c3fd88250c2217c46a94fdd9e3a0a3a7e5c06b07a601fc07d8d9d03c6045469b824f03aa3c74338806b07a636bc1478fcb1b6208bc7ee8d10a08700cc04150418916138a81fc647207b1ebc3e5882e9f7f16647df50018b32368c2bf9001005a0e9281dc19302e13f7e12781d50f5220ec3be903501a6022c7ef50398062344281bc11500fd40d607f8fdea06719c403583d31b5e3f2c1478db1045e3f7e7fd8d109f8700dc03f4fbf891a3f0a3e2c8550f8a0c8a3ecc2b912a11bce1e9808280d736bc379903300ba34dc02c8cc300be35cc6c8804700d636b40f28103206201b417587690ede36dc42287fb0fb21eb481585630b6a3f7c6d98da31f7e3fba035c3ef0b7a0794081824f00d61dbc3fd87ad205607442db85b505be36dc6d984b90dde1bc432d85750bc940ce02e8d3700b2330c02f80471b2236740f48d7305ca40c27f7c5bd1fdd40c6081824f00da40be79581d0a05b36cc2f88db0a05707947de50298a7e1582813c6a10dd540062cc85972002368a812c5950bea1a1c31b502383b6364402985b71eb9407e019807e952f36b46d18d5f08ee36746da82d9093a2a5a379c6f31986407c6d7502183b23db40694ff78f861a7436d8ff70f5d407e1f989869f531ebc6d987cb0b6a09447d444a1806601f224ec49d09e2128280ec33704b1406e20d822f12394066018811700f9405e0ea82931e3b3c743d24ffb80623f7608b807e9aa73efc6d9478790861e1a379cdaf0de616f46a9857f1fba076c7fd4fdd9ffa158c6c8804d1fba01a280ac2e503ad402e01e900aa0270c5c0d042c985e60c7215fc2c9057e0d0a804c403087d3ff68098f869fb70b9c1728fdb1b6d3f262f886109aa73f246a94f63859e021a7b0c11d02b9354e6a9804d1b21354e6a98db701f636447b18d111f0e03f469b90151ae63d842db81d51ffa075a7b1d0092026354c6db8d910b6e03ec80b8d7303263d141258f629ed316f47b45017a02640562db82eb1ec2075a809c5bd17aa2f4c00d8023003e368c6af859907d60eec1de842508420f4424290029ed30fbc7b450118b3200f41f583bb077a109400c900f88ce142a804c1031a6d3ff616f824b1d79354e6a98103021234dc68890091db636b46c88ffd009a3f4c8068da31fbe1f7c3fd87ad03aa16d47cb500d8b2a00f41f5900b884e0eea804c1091a22008c00f8da31abe109c7f45007884a10842854fef8b323fba6a9c5bb17aa2f4c08181091a6e34446a98023003e368c6af83eb1fd20f4421284210876401625f850a9aa73b6c6d68d91009a36c47fe8d5300d13ff66c8804d00c2082c7fa80691ffa368a801c5430a15400623d8db49fff15642724ffd8ed221143ec8023021234441d083a3081e11dc7f48d5e9db716ec1f78eda9fd300e407d81031e7634da379c6f31f923fa27fdc5e70bd60fac6d1858b1f9636c27f4c5631fd11a9635283429fd336440268fe88de73f243794ff987d617a27fbc7cb107d1d5e3ab87de9073210c41c4ff58b7a0fac7f9c5990bd53fc6422880d0add3fae00180d29f9307946c846f39b5e3f243798db71b2201342db8fe980d63f763b787fb0f5a3fa27d3cdb3087a34da799c04d0f8716dc799406d80d6000403646f39fd636b42de85951b22013403587690ee21dbc42287cb0ff61f6441787ad0f861bcc6ce8fdf1b460fac2f286710d0e36cc2da8fa704a2191a379cfdd009a16f42ca830b03ae0aac2da86f31b66368c3438fef87d617927f6c02307453fae2de83ef0b2a3f2c2f24fe79f4218ca7f1c6a10e121b1a7e5c68d1b713f266d78db11f9236b46c8804d1f9636740358d538ede1fec3d68769108a1f647f18fe707d6368c01183a307423e7c23b8fdf08e2106c6da8d5f1b6e344416782eb0072354c6b94fe7809a16f47f38db70b6e3fa60ea8fd39fa609446d94fe7809a3f7c6d185990bca36e43458db31fcb16d47d24fe3809a1dbc3fd87ad1fc3075c0e885b51fa636ca7efc02307463e7c23b86f31b6a0b3c6af4fd3887a3f361278d369f973f2c7e48dad009a01ac3b488450fb21dbc3fd87ad0f863f346b98fdf05ce36dc2638fd29fbf01340eb830b154216dc15583eb1b6e1bcc6d14fcd9f9201340358769108a1f643b787fb0ece210c3c387c305ca3f327e5cfc91b5a01340358769108a1f643b787fb0f5a1f0c16f81d7061616dc1558db7130e1bcc7e54fdd85be0b947e98fdb898e35ca7ecc5bd03ae16d46d9868b0e3a)) (q (ReplayFast.packedGroup 6 0x35ce6b98d911f2e34dc002805309863f7c1f68da30b0a0f4c2d881e7049e3d240ea4f9780a6130c7ef83ed1b4600141e985850b623dec7cb4fe98ce617327efc053000a16c40f38fdf1a6e10f46d9867b04a207543d787cb103e20bc7f1c6470aca173a7efc00503ce130c02980590b623f7a7f0c0dd00313f6e33d85ce9fb308344804fd3806e0fb40414fcd8116034a6d7c02d1b5d3dee0f38f7a9f9716bc7a48f8a9f8b0fc425c82fe9f8317d43194fad8b3e402a731c3811cc53ea626180050b0616146da8f911b453e9e38e86ee80d707f40354cc383d6330a7d2c407085d3c860f38edf04a23c827cdc403085d2a5e2df8a969ef7094433d8f229ed300dc1fb8f809ebb00b47828e851b5d3d660f587c31e933c7c2e94daf8b0a3e52688c4931eb1330e2d89014952f1c743754a6b81fa019a420c59d1fc51fe61cb81a08fe715942e84069803e01a23f7c0ef00311f7e2e08d911f4a36ca3dcc4ab09da1fbc42087f88edf16c481544c38986330c00281ff12191d362c285ad0cf6174234dc10900cd130e00285c5041d12fe2fa87090c6512167a48770861719b4771406b8d021742002c06b07a60c2c0028cc300b236bc10490431abe3fd46d185bd0fbe40e404140059b2207946c8804d1b5e16f403583d3000a35cc02f880d07a23ff47b48db70a8613046d685b707ba368c3f984850efa0752002c00505be36440268daf0b7a01ac1e98bd517a60bac6db869b1b5a0f746d185991fde19c425f800d00ba0ef41dd8d370a4e040c127874d0ede130c802476f8de21e8c37786a7093615247ce474d8842107c6888f871b620194117876f051e1fec3dc44bf9b5e01ac0028d9105d636dc34d8dad07ba368c2cc804d0b7a0f4c5ea8bd307a23ff42a184bf1f3a357c08e87f3090a01943b4876f108a1fec3a687ad03aa16d40058db3011210f421a8d371ef64042242cdaf0b3201ac1e98bd517a612123f9cfd31b211a6e00282df1b2201346d785bd00d60f4c76d84b900ba1bc43778d370aea179432d869b1b66093c2da81d48f131ebc2b787cb1025057e02f8f68800b36bc00285991b46008c6c8804d02be017469b8103049e07443bec7a5108619363b3806489031204285415f80d636bc00285991b460f746d68d91009a3b6c0af40059b2201346d785bd00d60f4c5ea8bd30efa36dc2db81d70f4a210c3b3864d1b5a0f746d180051ae6017c1e88ffd0a86130403284858206042469b8d11086e00f4285815d884a0eea002c06b07ba368c6c8804d0b6e075c3d5882b0f121e94421876707a62f545e984a702ba001408e80651abe040c08480411a6e34441de83bb0842124c24287d98876142a326cd91009a1df46db85b703ae1e9442187671b5e3f143268d91009a1df40afcdb70b6e075c6d78f691ae616f403583d307a212bc2a184a31f8a1eac41587890f4a210c3b38d91009a2f545e9806502be057407d81030212062408e8d371a22357c21b8fe90a16148c0d1477d80d60f4c6d785bd1b2201344068d7314d636b41ee8da30fb2017469b824f03a21e943d487ab108620ec41587670efa1e243f947d980d60f4c6d785bd101a35cc6c887d90f1220ac3d58fe094d736440268daf1db61a6c02e8fcd03a1203602f84c707a11fce03583dd1b46364402687d900ba34dc081824f1fd601923eccdaf0b7a01ac1e98bd517a60f442518543097e05747ce8fac8d371e9442187671b2201346d78edb1f8a193602e8d370adb040c03244d38a4e126a185c7d91b5e01ac1e9864d00b20c2c2698ff5209d134e2698db71b3a36446d785bd00d60f4c326805907a23f6c25185b7061636d434e86db107a20ac3d581db03ae074c02882511f4d134e6ce87d91b5a0c2c6da806b07a636bc2de864d00b20f446c88fdb0946131c6b9856d0b32368c23a869b09a616d46d9843d1a6e014c12781d10f521eac41d882b0efa1e240ae90350e170024069469b8c9a1f641858daf0b322a5c019806b07a601640ed808289a7014c0eb87af0f4a1eac3e5884310561fcc3df878909a60c340af854f071a06240d2456d9b3a36446d785bd00d60f4c326805907a23f6c2f2856d0b6a36cc21e865f0ca234dc1278a6b0dc215f22b6c64d1b5e01ac1e985bd0bd6076c2f28d9d00b20f442638d731b22014c25f830b1b6a150c7ed84a317aa2f4c0eb8f5d0f4e357c4228f9d101a368c2c78db9205a3f047d4430b9b3a36446d785bd00d60f4c326805907a23f6c25185970bd617940ed86711fb236dc2db830b00a234dc21e8db304a2074c3d787cb105e20fc323856d0db50c2e7ec8db71b2216dc3268daf00d60f4c2de85970bca016418580371f950c2e6d785bd00d60f4c326805907a236746c88fdb0a861f642cb85eb03b63f646db87c30f4a210c3df84a30b6e1ebc3e5883f0db61a6c7cd84c10bca0c2c1558db90d921b34385849900663f2a7cdc4c908c63e6c1854fd99b5e165c3508db91f5336446d785bd00d60f4c326805907a2131c6b980530bd6179433881db1b3a3f6c7ec868b205a3ea23eccd911b5e193402c8f691ae6014c76d8db70b6e36742de806b07a60f447ed84a31fee36d434e86db107a20ac3d587c303b61f627fbcd911b5e193402c8f691ae6014c76d8db70b7a01ac1e983d1094636742cb8f7d0bca076c81187c31abe1e9480f884301f6) (ReplayFast.packedGroup 6 0x367e2dd85ea9a27369401b805917a60f4403f80830b5603ec0ed81171a25025604a80bc9b1b1a2c2f247858f0a367c0f38d8c955b11ec5564f098ac60e823a8cf6b0ea135c66ba83d71ae13c0624c8db58a0210aa3edc7e30fb5369602c8bd31b6a36941eb8dba8baf20542eac5d70ac6175277ec68514413bde2cf8f9a9de7125472a4eed80b22f4a775c54d032d3b4620380988eab1d543d64ebd882e0e826cbc5950d0e17a2177c05717a60bba68bc7db0fc61a1422a42ef800a0bbc00880370062345c75e805707a236fc2d5817102ea02140c483830a9603ec21f82610806365c69d8d071a6a34cc20b81e71439365e7688eeb1cf2365c1298a729dd7079c1278da71a2a105c5394ed1943a36c473c4ebd80ae36e4738810101160f442d58db700a205c40ba818905be03447b5824f0f52076273ccd0d082e363a68bc00500ae0bbc01b803103b600440b8818902ea0b7c73c807500360f446df85ab1a2e34ec6838d3d1a6a19e46d18e8f9d0a392268bc05703b60b7c73c8e8f020234546868d171a1e01440eb86791e3e3922747c05703b60b7c4358e799b7239c4080808b07a216ac6db805103ae1ea47b580d09ce334541eb8d0e9b6b0f841ea8da69b6739242c2802d1d1d0bbe02b8bd300ae01fc0418db301f600141e88dbf0b5615c46d78db505de3996272855f0d2e2612177c1db1b5e083473882ef1a7234ec69785d5092220647328d349ce3364c6ca8d5d0baa124440c8d8f1ccb1f8c1dd840f08a90bbe0ed824f1b6206240b982ef04c224ca6dac1231f0a0064205843e9b67001402b807f01f6045c04181db07a216ac689820d0ae236fc6d784e50abe15640cd8697087e05cc20182ef077609846db893d049e36e2689cdb51b66014412781d50f523dac069808b1a2a0f846894e5980a2093c2d881d49c9316142e84dbf8b820f426dccd3b07ae34d26dbcd9507ae363a6dacd3907c234ea6d9cd9307c236526d8c051049e07547b680d69b5f1a1433e8dc09b5b16542f24da3882e3c2a6cec5830bad36462cf83ba9ae71a143418dbe9abf102c00c4d538d0e179269bc0d31eda07523c2c1fd03c63652005c78500152f56414864697a716f41e8485581961d3a094c1230251212e28a8eea908b0794818484380b63dca41fc5b11ee120f60f48f2c907716c47bd406b8b0201aa418c5b11e4120be2d88f5890570134780481f80b63af2409c05b1da120463808e488edf01243b7480f809a412a406c6771aa5201e026902a900b1bdc77947fb8df63bf2389c7131ddd1fde2cc8f148feb149c73c47198df21c623f5c6f71cc91c1637b87048e0f1bdc383471b8df21c6a3eac3db1b5d1e4e3ea87928f97201c40247598f961d623b8c7cb0ee110063fd84008eab1fec3aa477f8ff61dfa3f2c8310fc91e0641887808f77212c3dd432390960c8a276c85509d91d4e41587528fd320ac41e47e390761fa214dc84505351dd6422877488c3210c230474990861d222b7c8130add1f1e408856e8f7b203c2b744ed8fea13b23ddc7f709d911863f5846088031f8c20043238f8e0c8a14dc7bb05351d4e3de829a80171d4c00547518ea2002a3a4c74900151d563aa800a8eb31d6400547df8e1216747d147bf8dfe3cda3d7c58d1e8d1c8637e8720829b1bec0a641f783ee3c223d2c6fd1dd904be0be812e8d5b1bfc35647258dfa1c92393c6fd0e4d17f638085fc8e231bec388470f8df61c3a386c6fb0e19065e0bd81968e2b1bec38a477986ae3962185c549061513162e1880c861b0e1477b40c58dfa0312124c52b1ce1073619b833105f1072e06c8018800b00146c881cb1ae6092425184bb0982131c2628dad1b6e07341868d370ef23f846d14779887a36cc5ea8bd3086e142c2618d730396015c00285c5006e01fc0748db104a224f4349859f08460eea186c051098635cc00285b10396015c18682df0f4a368c1ed8f051eba20546af88431d5a1de412790350312035a3d2c0511fee00142d8824f1b623eda186cff7000a16c45e984c317aa3d2418681d689230f6c7ae430d87b61ebc6d187cb092220fc7da8db4849300146c885b10396130c6b9805707a217046d982491b5a3ea41868f7305be079c128867b1f12074a186c4c31ae6015c1e885c11b6600142d88d3700a2079c33d8f890fbd09260e584c31ae6015c1e885c11b6615c417f8db7000a36442d88ffd07b6368c01b83bb0806092469b843f00a2095c29f85490a9640146ce81eb05ce1f0c3d787a50f96210c40f882f0f7e0c341c68fe30ce21d146dc500b8aca191a802c17305de098449f4249898635cc02b83d10ae200dc1dd84031e32149c5e98bd50876142c09582489ffb072c4c34ff797a6130c0028bd50b0616146da84911b45072e6c883d309860fb46d180050b62072c2c28d731fee00cc0e68f491d7211c477d4f498b623d240eb4ff787a6001426183ed1b4616c41f88dad1abe079c7ae41cb839636420e6c1e70009072e26183ed1b460fc46d683d3078200142d882df098635cc02b817502e6004409181891abe36bc7ae87d703b6072c421807d0ef203ec0738d37039a035a7f0c3db130d09267f0807e8487090c19482489fbf13cc21f4491806e168c78c83bb0922120c8244f978cbe1a4a6d8c4c3006e2f4c0028bd50d0219ec6d88db30b3e10d478c8ec70775))) (q (q (ReplayFast.packedGroup 6 0x38fa661ccc31c6e3c3c6ad8f4303b6228a7a1c05700fe015c1e983ed07e6384c71f8e290d0a175440b8e950faa35dc6b58f431a553c3e66180c71e1e0fcc71f8f611bc93e16028824f0b62405a6a1c08b1a55330e6618d5b1a8638a27b0c3d31f0934ce0ed8084998734cc695803100aa330c03e4f4787a601541f683f31c2638fc71481e71e8d330e6998d2b1b0a38dc7da8de507a6330c6e481db07da0fcc7098e3f1ec216c47b64fb59a6634ac02a8f59806201fa6c6c5b91b1936c61288f589987076c04880551936325c10182071bfe379471f80530b62330c3e988151e0a384c2d38ecd07da3c6421b843b1d82149c8074d339b0a38dc6998d5b1f6a01546d88fc31c2536c604281db00aa026c7e88ff70456372410182071b6237fa7fbc07f123600d41214db19bca36c471f4fe18b2606bc74683a29fa30f547144fb581363ed47e883ed07e6384c71f8e29085a105c44181e71bc93ed67da8fd1821638a27dac1db07a636146f28fb51bfe080c1048dc91c7e009c11585870b623b7475d88170ba23f2e3428e289f6b0c0c17282fd10cd34ce7da80ff1a653ede2d381c69a67026c1f68e131c5210b46994fb581fe026c02c807f006a3724121822b10c13ea613388609f47169c0e24f8587da3cda7bdc54320113dce7df8e129ee300d403e4a1186060bf41728a109b63014c1728db09edb00bc2c385d1102e3a5475d83a1035e103c1138f7e9ec338a433c8f59887a390a7a3c5b11eb23d1c7aec11100f93d660188f479a561a147474f379c52384c0f38d311ab53cb601783a3036211c47e84d318b6234c26b0c5b103da0752219c04d03da01a2216c42d09e610ca469c02d1ac1234646888d3099a232a790c6290d253c7e09181cb1e9d3a3e7478d769e2b0e0c17d448988da1aa409744818912120274ec2ab010d345e20b8d171aed1dee2fc877a9d370de41cc4e79854a1efa6d3c8570e35363e111857c9a7713e4280843e81af3a142ea40d581ae001c06a4d35902e1732699c41710d9343612986469a0f152c0cb45fb8bf61dee049822484af35dc20b8d78824b095c00281250ef634cc1e983f300b20fb469d8d350b62079c3428e49102e3a546bb90191a0d1dee092825707a600143bd810707e601641f68d952032363c3428e791a1a11543ed8d768ef7049412b877b000934562c5808b005208bc687c0ab1d360e823bdc3d307e601641f690190ef51f9e2d881e71a6d1dee08380510ef616c40f386851cb234dc3e9808b102a3924687477b849e01446d38d15011600a420b80d30ef6400474a87750fce0e8405584550ac609ec69b4e71831237162a781a48293125c0a44dc38b72165434385e69b8316542f34db7882a3c2a6bcc7db08a9358623b839e9a83100c2144d3d870a0d0a697c54f0345228e02b807c8baf160433f85cc85e3014c661412584ae0fcc12b807300f601e40ed83d3000a08342eb8d3b1b2a0fc41f68dbb1b4e34bc09285b50b6e37046e284391a7a0c5417887a3832e0682092c1db1b2a093c08380511f7a35e469b87a70f56062404480031d2a3a747cf8dc3024a37142e187a3062a0682092cd751b2a1b4c17584a710ce228c7b080190702358409283009a5f350408380511a5d350e08388749a8316d42db8dc11b8a0bcc69ecfa71b8d34be6bc8d370312022c0b88db71a29175e1068257000a34bc03d81db07a60fb42eb8d331a6a014c41885851a7a3f2c7a48d4105be3e9c6a145d78bae041c34285d51b3620643f184591abb153c69cc397035134be12b8d2f000934c62c286850ba220543e98e589a5f0834039807b00f2076c1e983f107da35746988d331a7234d42d88585092234bc0918ecf05be0c4c7a4814908e23ae26aec1db0bae35bc6c98d8f020e1a142ea881710323a543f187d508b235742a78ecf062a06a22ebce590d0a1f4c2eb4e6585d2129c4af4db98a4610a26dbcda71b76005c091812b1ac211dc43784990a4e02f26d8c5851e9136be2018ef89b5704fc0974da38b06174a6bbc0291b4535c63508a969a270de41cc832705ed0bfe338845485df163c1d142579dda095c1778d331a2634ec0028d310d0a016417f4bd58fa6075a17fc1e70b62014c17f8dbf1a8234f47c5825110761ea42b28bd49a7f12341de42579a260bbc002805905fe36fc1e885ab1a7e095c0028981120a35c46d581e71aed36ae6dd84a71b89095e6ba8d6f03ce095a69fc0591b7e344c0028d3f1ae336bc7324d3f800a0bbc68980591b7e0f442d581db04ae0bfc69f80fb130235c46bbcd93094e36626b8cdb1049e055c49989590702098269fc10710d51fce2a58383032d095e6ba8d6f1aee014412b867903aa1ea43e98829102a1fcc3234d139ae234cc1778d711a6200146898eed1a7636e402c82ff1b7e16c401b8f911a8234f40418d3f05d619e40ed85831f123d7a3a8c75101a536a601b8da58b320eea6b8cd1305de001402c82ff17a636fc1e885ab1ae2013c78a8083010a00dc01880fb1b6e39c40458da904ae36946e283d71b5536a66e083d71b513c5600282ef1a2601645e98dbf07a216ac6b8804f0ae2076c7fd8f151ce2041c0458db71a6f093c69b4f15806e0eec2018fff087d35e60838db09ae335c46ba8d6f1aee00dc7c880510cf2095c0418d7903b6160c7db4d139a2600126d2c2eb2041) (ReplayFast.packedGroup 6 0x1dac3db824f05151c2e6b581ab1a0a08cc6ff8de503d2007c6ad80490e16158c454ce29020a01943b387d31f791c2e7148d6b035634141198dff1bca07a400f8d5b0092041403287670fa61c2c6f281ab1a0a07a46ad80031cb240d2385c1ab1a0a35ac00f8de5046637fc0f48d5b0092041403287670fa61da474a80030e1638fc2dc824f03a20b946c2815f1c6e0f8c7ca8e130b320fac2f488b304160c1472e81b311511c2e3858d6a846735ac119870b1c7d1e0e2d38f728e1737940d58d0503da007c6ad804902061df472c42339bca06ac682870b1b92077c00f8d5b009215b46f281ab1a0a1c2c6e481df003e356c02487690ece1dac74a8ebb0fa61edc081824f1f7a41640e885631c8a0b7c0d885970556391c71b82330f05391e00185b907de17943388293071a0c623c1c1ab1a0a007c0018f951c260fac6c68e468e17356c6f2824f0356341408181e5040a166c00f804900ca1da43b390011e8e38dc3858782a0bb3e5470947838f0606ac682801f1ab601243a7808b1a5600ec0e382ab059a04f423c8e44a0b307c42c882bb20b1416e01f80d29e5b164c79650598362415e3d08f8300c9415601f85a505a2071a829c6850ba91ee6298845f0f71414601e83b89a7f0fa469f504f835601b4682504b8b0e3fda822c5a700860efa81ccf9307f940d671f868b1c8d40ce3e78390a063161c2d6867b1e863fda535c01d009229aa816c04d1fc940ae084806c9ee7010c1de43fb896a12bc2854003800638fc0d58d0507f6390e1f28e289a87103c1d043fb9c86000c71f8e2907f606ac682810d193301b47c1881d1dbd1f6640e8f8300d9050e16581428f631234774400383563414001810d1c5115a62c98f94871f0104779400383563414001804d1bc9000e72183fb035634140018d6b003e01943b387d3071d000e0018e2900ba06ac6828c9b192e192c2b4801b0042008c00e8dc91c2634ac2cd83eb077a3b045e984930842343a325c1ab1a0a0f8c1ec8f731c6d15a61fd81ab1a0a019c3b387d30ad119262cc8cc28ad3390c1fd838f9fca3792170c4370fb102360898f568007390c0d58d051ab6000c3e9808d1bc90ab622a829b8fc61daa001c0031bfe0a6c0d58d05020601241fd864c853706ac682801b0042007c6e48d6b01a708142cd80098596071a001c1ab1a0a040c1fd8e430012000c011801f1c2635ac7df8e3701a61d9c036823387c638a2069c1ab1a0a040c1298049208902362da88068013390c64c83fb04a606ac68281031a86012481587690ece209c3b587b7200203540698009011a08cc33e8e2884673aec14782930ad20d241c7853b0e32215c42c87b106461e6411982ad031e06c41708567053515a632485690c95350e0d58d050206390c129804907f600740458d43205706ac0328d04a047103c810c593074140562c98ebca02310142fe500f853a0bea7bac0671ed33cac0ea4f478b7a36c61f785ea9a8741143b34cc387d60eea1fdc1ab1a0a07946f241ab83560fec02c83f11ff50fee66181db1a8637fc6f283fb1b0a014c1048e3f0b62080c6e48d2b004e08ac76e879b0fa63ef47a34cc3998638a2699c3f10105330e0d58cc3006e0fdc7ba4cc39a56042c1fd8d851c2600a420b8cc31a2e356c045804f00b20fec6c28d2b2086020c6b58035023a372411587738e921dcc0554d17822a02121fdcd2b035636c47b48e131a660f4c1fd8e291c7e042c68b4f818fc61152699cd2b035636c47b48e131f0200d46e482431a6608ac7148417085a27a26d8cd431bfe076c10182091b9238fc6f2858704563fdc3cd879f0fa61edc72c8d5b1c521a140858db1051d40163c3879a9fc30e8474285d09f87044403f4f07849e07426a1c1ab1bca078c7e18e3f07f63c1c2da8e4300b2057c21e8d851ab6014c1728e29049e041c0e887a91ed6034c7fd8d429e0f3f847834ff7804e08ac0d74fe183563fdc6e485910b263f827fbcfc31c7e37940f183030356081c7fb8d8505fa0b945094f079f8638fc6f281e3060640146c282fd05ca3f2c3d38ebb1e0e37241038a129e0f3f0c71f8de503c606ac8078e131f223efc7228d6b05723c1a807cde503c606ac0178ffd036235ac15582b71c8a123c04350059f8638fc0af81aa9ffb00b415a81b09fef0fec01a82071f013f2e02990149f8737940f181ab0b620fc47e58ff70b9e20543e98e591f86356c029843d1b0a390c25d825103a60b7c4214ff7835616142c18fe19c263e447224fc38b6239647a3c1d51b62356a79bc5a5038d3c9676185d499870fc40d5c1ab1bc91bce1478f250ba906ae0d583ed1f8638fc3798cc31e8e3cda0d5c059198606ac6e4803501053f461af8e749f87330c02c81ab1b9200d41f980829ec302dc21646f3998601640d58dc9006a1bca661c1ab1b9238dc1038e3f19860f847144cc3998606ac6e482071c7e3f2c6f281db0baa20543e98e591ec13ed62cd81c49ec304546ad4f439d76205c2e84d0f88c6400a0d5ccc3022e343c0d58e371a56090c1158f4307da343a7a1ce2912360f8471f85991b523c64787c5271f35343e709802f0b26330c07d8e37022a045c6ad8e291a560f5411584170116343a699c1dd1bc9330e71b8cc3003600dc01a80330062384c6e48d6b1a5611dc1158f0f1a6608ac7e88fe09e1f0f4c1f98fe103e6)) (q (ReplayFast.packedGroup 6 0x1e843bb8f83167e042485c8b3ea07f2cfc00d81db0f5e1e7c3d087771f0640fc01b8b07021242e662e84190156001c032503f967e142427b84311882106c48e43a586560cf4122850902fa13dc0bf8ecd08620e94620901b167d0e9627b850902fe05f47668431214a00d400d832b067a09142f88677074a42e456c8b2303ca40fa85cc22f2172106c2c5880d147e20941288ebf07422bac1ec8bf8a17308bc5798bf504a207944ef43a58cee00fc01a817f02fa3b3400d81db037242e411783a515e604245fa8f1d84a216d4026828f1e3a075285ec485205542ee1f28c30874b08bc20d858b101a28fc523882504a23afc1d2813b170542e60ed86770be200d456c8b23207f09442da804d207e0752851d0b921462cea85cc22b045e2f7a85bd0b704a6093c60450b78a1213fc27b850516aa2dc61288b70a16b2fd41278b5ca1673cac03350b186d60e42857d0af0832105459550af965e106c61850ada15a07740f88aeaa15b2f240f28ae6a15742ac0f981e7179142ae5ed81dd180142a61f683eb041d429e20b8c589e8707cc7a18edca14b05f40bf8018a14708b458f47fb8a520d843fd50a18152061a84fc4d1117d427630a86210af9228645084d11139426e2cf859d092d42661d583fca12f058c0b48018a12b14cc37c85150f75424e110825ea123187c309857ca11f1aec360857ca11b15e42b886cca117145483f8e930aa1422628a907f210f3a4c2a950858a0213ec2645083832242067548550a0ff0d4c04f8186a0fb0f641eb8d02a0f7381c67483e51c210986336825d84c20cc412e507981d2197c12f50778e6241ce32e9072a0eb073412d507387121c9a831c52520c541c6235812ea0df0d7474b506d898a0be2835c64120d30ddc29d871aa0cf102c04c50658b4207126c2c1311b09418e39d8e96896f15e425b50618a361c1a82fc6a708dd3ac60638eb0900b146c402505d8cbe03a421f504f8816037404c50358dbe1b947fec6230c2e15f27fcc36d0e313e561a886b10e0935ae1b18d6a9de702cc7794f73843603a4336838904bd3c1e320871a9de702b400c4eed8366082a74ec3ff09d9397614e82d69c8f13ec2174e458b3e0ef26b5c5251ad5390e32e838904b538fe429871a9c6f119c0974d6b8e6e35aa714c5a1038d384e1ab851f0bfe1c1a6ffc709048137960d982d49b930f2c2be4d858d5e0b5a6b5c6271d2d356e31480b7048934ae1bb87191a0b39340c84c9b9fae0612454c337048121561988240883b13ac20e447f88fe142a426c6d90e311e76072825e8f0f21343f2841c8edb125c0208d908c97053c36982fa8adb164c7fb44c18b36124e01a81c488730fcc77642ef8b323fe2119c0490ad906ae7fe879d00d9034601081091e52412a001c0d1087a000a0aec5b10b0e03f634285d081a711ec17740d1835634146f2815d01a2077c069803f1b91034611981ab1a0a356c02480fd1c26008c21c80670ece1f4c6f280d11f790a2e15581b081a3034411981ab1a0a356c02480fd1c26008c21c80670ed23aec74a815d1bca158c2d883a31c7e11c482d828b1b91034611981ab1a0a356c02480fd1c26008c21c80670ece1f4c6f280d105be3c1a068c233035634146ad804901fa384c011843900ce1d9c80087691d2a057426084930312192c2b183a308e23ee4695808b01a1192e11981ab1a0a356c02480fd1c26008c21c80670ece1f4c7de8de4898337fc11981ab1a0a356c0248de51b0a0b94422449382ba048c0b7c05f02dd10e621c8d5a846703f470981ab1a0a0f6471441f782a21d3a07ec15d1bca06ac6828d5b0092010406980fd1c6e3efc71f81f71b92008411984c1087306ac0818d0484671d9c3e9876e83ef057402080d301fa38dc2d38d3e81a705746f281ab1a0a077c0f481ed1b9237fc0698e3e81fb05746ad81ab1a0a07dc71f8e29020a192c07e41f7835634146ad83e7020603f68278de5035634146ad87670fa603f43b78e3e81fb03f4695815d0082000c64d8c970b320fac66183bd084210e468840fd82ba01046f28d5b035634140fb8e3f03da16c41198ef31c8a160c07e8e3707ce29ac24285d281fb07dc71f815d008208cc7798e450b0637940d58d0503da356c07e801d009212341de85a71b92124c3b484c19c86019a249c1ab1a0a007475d828b9d3a06c2119c3d31bca06ac6828d5b03ee38fc2d881ed14d61d9c3e9880683ef16640ae80411986100c0ae859900820fac1de84931986026c217415d9bca06ac6828d5b0092000c64d8c971ad6007c1198dff03d207dc07d80650ed2056474a8d850516158c2d88e3f00be057c71b870b1c2616641f58dbf087210d4260850b023200f40ae470b803e0f747ca428b9ab606ac68280491bca35ac00f82331bfe07a445441f79ad606ac68282331bfe37940f4801f1ab60124714810500ca1d9c3e98fbd1ab606ac68280491bca35ac00f82331bfe07a4714810500ca05646c287691d2a158c2d88e3f02be38dc1f181f720b905663b387870fa61da4172811d03a221540ac41f783ee38fc0d58d051ab638a408283eb10d507de0d58d051ad6007c6f282331bfe07a46ad80491c520414032876d0f821da475d828b0e160e340fb8dc900863d6c155830e851738a4113870b071a35ac0d58d05046637fc6f281e9003e356c024810500ca) (q (ReplayFast.packedGroup 6 0x3b3400c842b007e095c6208b890b5a2e842e88583188a1c2486c90df1756012c868811d0ed231943a750df8b4206e40da86c90af618ea632c09d120d2e8600e8817103a3a547c190d121b22e8212bc01d03fe095c40b881d1d2a3e0c6bb90d121b22eba12bc74d04ae31725f6c671217e433400e81ff02fa05fc2fa86890b8243243b48f831d2a20745f685a11d9a43742be8c4d1aee392406985af18c21a8463250dd82fa05fc7668019007e2e2c6bb8b88974305f40bf8ba1175e3b346bb8baaa193007453580670096436486450cd83fe03448188049009643645de90c9887a2d32815d0bf0ce207fc5998d79163e00847b18f83103a19c40ff85d49ec7019c0258f629af307fc0be817f1d9a0064595801b1af243447b1d0d9163935e67c1881d1c9216c45914a3f947e39225a1cf63160e19ec5a18af315b235e457b4f63874a2c4c3448b4315e62b6428484f715ee10ac34284170216432c4624d799aee105c0858d78968f07cc8254b4395b20e9419e817d065605fc766823f15ce08ac0f99031160e17d45a1868916252d0e2cf817d02fe18dc57b868514aa0eac00c414b82fa05fc0a58b4315b22bcc7668ae703e6412c75d881702fe05f47668ae703e6437a5a1c1ff16862cac5a385d50d0a30c25a3c1ff21792d0e0ff8b43168e20747c190cc97d301043654b478baa1a145974b43968605fc0be8ecd03fe40ac7c1881d0baa1a140024b4383fe412c81887a11d763e0c40b8f630ba912fe0ff8b4717d203448188049194610f45bc414b874a052c0ff8b430ed23e0c74a881d0baa12fc7824b43829607fc86e8b431d2a205c2ea874d1ec71a145978c5d14d643225a1c1ff004616143ea83a31f3e11c45a18b271aee306a5a1d02b16323d8c5a1414ba1ba2b64577814b03ce2baa0a5c14b0b622baa0a5c0290b0a05f42e98491102e2b8474a8ebb07463e7c2b6847116162b9c167803f029543762c2817d03fa43742e98491102e207474a8ebb1f06433456c8ae1005215b41d18f9f15ce11c4585803f05a2052a86ec1fd21ba1da440b90cd21bf17543428af6a1bb07f40be817f1d2a3aec3ea84bf0baa20747c190cd15b22b842b68ae7007e0062866c06d2056433225fc5b10b5e16b42c286710d0a2bdc0118fcf07420e8c207847118c2167486e8ca3097e32b286ec8411825436e2d785d2a1b305f40bd84bb02e1435e2af8397034943562bb863aa14f11dc51447718fc21dc481550a3885618da647c5951aa5281e1738a068f5f0fd42f543a5874a42946478b03006a0cac19e82450f5e30f459d90a318b213dc2848431082e2472647c3a5214a1ebc61e8b3b0036436c5ef803f214e31fc0ff83df21aa10f4647867b0b5a3a3c62c50d5874a42943d78c3d00362cec86d8bdf007e429c63f83df03fe2db453587691d2a35dc62c50a7987a42bc86c90a6a15f079460250a7987a436c5ef90af0ed21d9c74a87d321ae166c2de90a707de3b6c2f58003040a30143e18c24a14f2e4c61e8c71214e234a857c109215e434486a8c70a1b707c42b687a11f0640ac86cc3d918b11ebe59d801b008600dc8518bdf160607c408487af00ca435e0268c04a1ab057c5dc50d180960192857d02b07c631623d7c1f10ed21d9c75d87d3035e158c602804d1f7a3f945b6843d191d0e96852832b067a09141d290af06560cf412290a5074a43443d750d3811603fc05550d1845e0cac19e82450a1213dc217903f15ed431e24582daa15f1ebc28484f7006e10c401b822f218d1ebe28484f715b200dc01a84312146431a1d2c7af214a006c0be817f165e1a0c08683a51d9a2cac857858b07b235e41d043a58f5e2cbc086868300c20e94852801b02f6428c58f858d03e243443cf87b7052a0e3421e81190341434685181af163d43360868b2e8f5f1ebc1d290a50036433420c90af18aa010c0ff90cf800a412c3d08f83087a08cc5b050cd8a1213dc2178109045e01841d2832b067a091444890cb887a04623d7c3a5214a1ebc0f8858d1fee1e847c1879f0eee0424117801b00ca001c02480ab0832432621e8b608f5f0e94117832b067a0914284817d09ee05fc3d78ecd0862431e857891c8f5f08bc195833d048a1ebc28484f7085e00143418a590d162fb2862cf2700cd345620d8d14874b0cf4199825b074920964128ebf0741430e75d87b4a17f04340848b2ea05b31041ec8c5c8f5f106400243a5874a1ebc816832b067a091485f50c18a6a420a85fd0a30a1213dc2178005207f106448e4a3f890a019a3d7ca3f074a42b42c6902d147e0cac19e8245214a0e9481f86770be2428c3d7879f1046184420c8af7205a0cac19e8245214a0e9481f85f1214619dc2c687af0f3e208c30884190f6e042485cc28f04a22fe2816ca3f06560cf412290a5074a40fc851801b163e2b642c681f1035e1e6c3e9902d164528fe195833d048a42941d2903f214628fc58f90b903ba2c8a85cc58d006e19dc2f8801b217e06ba51fc4f70a12429401b843106560cf412283a5207e19dc2f890a3217228fc2c687af217f1e7c41190af0c2128fe01b817f02f62f3c20d8a3f13d2094c03a80f916a142e601b90b9179e106c51f8251179142e601b81dd123a106c5fa503fa146142427b8b3f17c640fc85c8b07006e10c4620841b13d2077460450b9967e006c0f887af0f3e) (ReplayFast.packedGroup 6 0x1941d2850902fa13fc27b817f16462c5c58f81dd087e006401b842b16562d948128d31166d2d9628484f708562cac81283d7166d2d0e45d80a9111d2cfe03c807715ab220c054887c94e701940be817f14e5221e032817d02fe221c539c0350031221e4438bf9165e019419e832b066608fc002822b03ba045412c8b61049e277c03a90a4910f2cbc4698b6101fe221a469c33d066605fc0bd80f9119f10f412d488797f22cbc032833d02fa0cac199817f04b22d841278019006a08fc002822b1115209e15b89e08efb1dd405542ff81d204620a5c5950d0e052a156cfef1e2506b60d68c3507b231420d6c3dd07c630c2068c23f0c71027629d8d2a80cb0cf40be833302fe03440328ad915ee2bac085809d035a0ab412d8b0704a216d433e82ff1d9a2b9c013822b051e1ed43d98ebb104e402c0d742ff95d62bdc56c8509066613dc19c842b15e60f5420b8afb1db6057c587830115c60bac53442ad835a0f4c06885bd055a233c78941ad813a019457b8ad901a216f41d285950a1205f427b850502fe06b42fa868705fe3b3400c842b15e600fc1568637082e2b841f781b515f6126485342ff874a03440d686870bea1654284833d065613dc11f880b214506b604e806515d62bdc56c80d1067a05f4195833302fe096c58382510cfa06b476683eb047e2b9c1158a3c835b2bdc56c850909ee10ac579841713fa29cc2f18a80813b01945758af715b203441d285950a120cf40be833309ee14140bf81db03c642b45778ecd20b63d1c2158af315c2126457d841708ee370c12d8b0704a229fa032c3a501a21654284817d09ee14140bf806503b607940fd90ad16462fe45f88ecd20b63d1c2158bf509322e0c5fe841708ee2632032d0bf01a20e942ca8509067a05f419584f702fe0194591804d013a06b421587b900ce1d9c3e98fe505fe2cfa0d6c09d00ca2c8c02690bf02fa05fc76688cf097e2cfc0338f2b1fc902760328b23165e42fc0be817f07b22cac76688cf097e17a459f4065a17e03442de83a50b2a05f40bf801d013a0f4c3be8ecd00ca2fe45e483e304562ff47df815f17062e9402590d120b21da46068ebb1cae122c0d683b70556189431e4065a17e027406885bd0efa233c00e804d110e31741f18c751db6057c0328ca3177a1d9c2db82eb17a9233e068880b0749221e00e90bf0bd11df61e9801d217e142427b842b055a40b42f4874f97f20f645fa45e9809a1df47f242ad874a165419e817d065605fc2fa86870c6e17a4759823e813b42fc06883a50b2a142419e817d065613dc0bf809d08560ab417fc5f50d0e18dc11f8019036a370a156c01d0b7a05f40bf874f003200fc156804d00ce1da43b3876b1d2a1f4c3f18fe518ba31045cb841701a6234c64f8c7507de0bfc72b42ad97f230245fa867d082e0ab4036474f803a1d3c5fc8bf5179215b474690148e9f007402680670ed21d9c75d87d31fca2f8c2b68c40813b42fc06885bd074a0cf40be832b02fe3b341f5823f10160274026874e813b05fc0be8ecd0b2a02743a7cbf918122f2433e822b14aa1a34609409d803a019c3b587e30ece1f4c3b48ebb02fe05f47668fe517c608ac0d6801900822e5c2f281330ce21d3c04e845518b9202e3438fee81a3034419e817d065605fc59b8aff18aa300408481e51016320c4438c391d9a08fc5ed820f0456432c43e48879016320c02681e50212007420b83d900ce1da43b38e950fa60e842b18411900e1042405c04d03ca042400e817d02fe19f41288fe50f521eb43db8f83051e019c11583d917b63b3461c47b9803a008c5954777873206923b8c80b03a912fe010801d163d104621e8b68829716e42f240d1874a052c2fa80d107a60cf40be832b067214140bf82570b3e3b3411f841115b22b9c57b822b004e07cc82583e10f3e2bec3bb85c1087a36fc56e84b921a6103c2be83b70c761ae4356441182fe05f406882571d9a052c0ff83e5165e3e1c867414b81a205f40bf814b1d9a095e12b83df2175095e57b83d715e5052e068817b02962b645838ae715ee19ec11581f320960f84085879f15f61edc14a838d034a157c589414b83fe0f9485f8b2f18ba001433d822b20961e7c3db90b881a31dc45a181ff029642fc0688ad516662cbc3428d79163e161c0108f630ed21dac7c18e950fc620742e885ad0b5e2cfc25f84b91b7e0fa421e8b2b08b2115408c83a30a1e10443dc88ce81a3142427b817f02fa0344766842b074a16845a1801d217e1dc40ff814b0032095c2fa86370c6606d45b290c90ed23a5486e88870d0a30c463480d30e123182443d0cb110d2d962e28c5107fa3bf212bc14b168642fc06882570d0a05fc0be80190a1213dc766842b0ee207fc4858993036a02a4492425782fe05f47668c5118ba30c433d825681a32d0c0a58b65219a03425b2cb430ee207fc0a58bd7000a1a145b28be30b5a3a3c5e783e913092d96002868502962f5c5a190bf0ee207fc86487691d2a35dc5e783e9219622f23b8cb43029640ac0ff817d02fe2e8462880d117ae3b3461a87711aed03460ff80d12062012463a843d16c92e861d2814b168640ac33881ff0b8a05ec8668bed0d2e2e845f180050b5a3a3c5e783e90abe06941cb8fb0974317141d28b43029640ac5f686970ce242fc866801d03fe14240be84f702fe))))) (q (q (q (ReplayFast.packedGroup 6 0x71c34280ab16aa2d3458b85b1003a019c3b38f830fa620747c585d116f2160c3508b748157011c00681c702861da43b38e950eea1f4c72c8b23003a022c6bb8bf502021684006817b0fce02ac20783c51d81050e0338a6b0285193674f87068793019402e84bf00c2071c1e48b650c9a01741e28119110119361f28bf9049e2d821e4c33300ca017419e825911fd071e08081c7177a071c32681db027a2bfc3b589c2838f19340ed8aef0ed604f453987770b76076c2ca8aef0ed6019400681c709fe0ccc6e18d9f055a2fb4393831107921bba3bbc5bd15de076c3b58065001a3ed42ca81c7067214145818777059a1ab42be86170bcd29ce0f28a728eef0ccc27f81db0b2a0cac27b817b0bce1a342b087769607076c2ca8db08ed700ec3b54aef8c9a42b2156c59505591fe63fc8aff15d607ac5774ad79606270c57f47578eae411a3fcc7f915ad2c0e5818c0103be2f6a581c1ed03f22f2256bcc2103da2fc24e1caeb03c22b9a3fcc20103d230023b5c5a1047a0712326c64d0e93003401880648c9b01640ed807d022e019222dc17b0ff104060808c588527093c119c7490c9908a600e8a6b01161d243b341ab83ca093c172902f0465056619e832b02fe02f4060803b048104060d581011676056419e832b0482045c42241ab960608a44e18b6d009204140ac8bdf0042040459d81ab007a0f4c1f283e318fe31c42cc8d3f077a2e4c2459059192508a60bf8101167606ac01e833d02b20cac12080c3081e2f7c0f889c316da0124082802115ae019c3b487670ed63aec3e987b70fc6309422d8c051f7a093c2b181d105260a3c0d8829906920d9c11487c50a2a1e2c0c34c25835619c43428fef18fd06ae0ac8bdf187a164c01784f70a1210a44e18b6d02022cec195817f194603ec69b8b0307b20124695806717721da41138e951d76030c1d181b1007211c41558b9303561c2c0698c2518e2324c31e8e9702f6435a69bc33d065605fc0188241018534ae0ac81f117bd328e0ac810116760cf41958c9f848221125dcc593005e3ca40d749c382b2040459d833d0656090408988458a1213dc0bf80c1017600f4214415982022cec0be817f007600640238159180a040459d803b0a1213dc0bf805900ba017c5818b6d177204144228c3d0852008c0618227049e0794698806718fe1d9c3b5859b0b7a1f4c3db81d1051e0b943388c25040a179a422c05f177201745b680591606011c0ac8c05067a0ccc0bd8c9f04b2093c0f289c313f60f244ff81571089327e5b68105177205646028101167600ec0ed8c9f18fe16c441e8c25049e1dbc34287a90f5a1edc7c1828f00ce089c00f8f5b05962e4a64fcbb916da301419e833306720fac1028259184a0bdc12782e514cd05666028c9f008e34ac58183e507b20f8c6518c7f187a31c45dc805d1f7e2db45c98105003e34dc0ed820521a205646124d378b363d1a695c059193f040459d83a580764292080c10116da026c02e83a495ab077c033416f993e2b52080c1011606026c02c83a4820330140f2809b0202142427b842f07ca0f6463f8c3d0b32330c00683a48203022c0808049180a05bc5dc801d14d6325e3b3824f0e9105be602801d009242bc6518a6b0ed21d9c74a8c970fa6075c16f816e992f158c2d885b718fe325c26283eb1d7a30f2651c3e507c631fc0af8c7082df05f40bd816e8e9340043e981d1019e05443a4489f849e227a64fc09f13d1319629d819098c316040f685d0947f095c51f8c30986b31747f28bf897fb147c1ab870697db01945f68bd500b204625f6c06501c62f560bd81a0977b07940ff8c009743142427f843e96a312fc42f4b2b968e2c2e861828e95b3093c4ef4a7383f62fc2445c2511fba3f9209ec065027a017456e47e7844e404c0e4413d95b212fc032804701162bac09e87e715fd04f6032805f0666031c19e825915d6093c4458b0b15c62b640458047001a0cac5a88a730b2a2cac11f813d038d2c2e5718aeb06660ce457782f703c60b944fb413d85563d1c82d82cd15f62b845858479023a002e012800b02792cae7da8b2a96a3222c0328aeb049e0ccc063833d04b22b64006832b048a2c0c7da822f165742b44ef488b95d6093c19980c7067a096456c84bf06562cac1228b03045e04644454b2b9656031c28484ff16a21a1c21f4b5180ca0f1459585950b7a1792595c1db00ca2bac56c808b097e011c57f85b11a6d29ce1138a72963305ec0d14a738456419457344bf94e62cac85f8ad8828705f400f84bf02862c62595ca730216042457b4a7380ca01545398b1702162d82539c0ff020e2cba2b6c02f0b2629cc2b64b1f8116014469b4a739d1a0e82443cebb102e173a3d0c13b03610ab634685e680cb0ab446982ad022a0192156c32b067a29cc11f888700ca0e9458f8b2b216e0ab45a88b65168e1e8475f8b431aee42d25b2cb69049e30025a8cbc9049e2d42156d0250d0e0ab2595c887163e042c199833d04b20cac539823f00ca0e94284817d09ee05fc5a1842b165600645b290ab174208ac5e783d717b52e86445807513bd2d9628484ff167d2d0e0be817f006e0062595c887163e042c199833d04b20cac539823f00ca0e94284817d09fe13dc0bf842b00322cac8558b3fa04a10fa595cb3f168601d44fd4b1f867a0cac539823f110e) (ReplayFast.packedGroup 6 0x10e42a183f30b323c646d4852708c641221cfc5270806343a12bc0571d9d06b650182731431052e25c86ee828f16747f34143857606c209ec47b02030aec505404780be436200dc1010a1205f427f817f0296006c02381ad0031011e28484ff028e10fa00dc01b008e050c57d8af715fe0f84342814b15ba041c09e81c7020205fc12b8aeb049e34c472c8af30f52109c3db80c3044e0a3a12bcafb15ee2bfc1f0813d007a2bcc6988aea82f316141ed883a8297017446980470286044c09e41438e92016485240ab8b260e7a034c05900fd006e00d805907e2130a00dc047038e006c1f48af307de2bfc2c28af70d0a0f4c57585b11a62392456e88150fa610f402e8aeb0b620f4c0be817b160e20ec128805303a60f0457182df02f1006e02380ab027a044c0238101003601a457f401b808e04f40808fad04ae006a055c01b008e04f40808fad0156095c57f40ab827a16542de8143015617920a1c00d0296142427f88d3087d006e023813d0202006c57f814300d1006e0238101027a2bdc7d68af3038e1714342801b08222bac0898d3115b9006e2c2800d0036205c3a685d1160e16bc6df84b9161d1046023813d038e1044080401b9d763a542c2801b007200ec1d18ae10f422b9a208c0ab0822083c51044c39ff60192208c17f047a02ea1cfc02f098507de0178593035d02ae0bf80bb0c5202f2023c0ab0202142427f804700ca01740d6c1f7087d06ae02e88d2808f011c0a1c05d0359011e02383d3020202ac034c5bd0b2a354c5d0404780d205fc0be8019028602ac080900d00d2071c0bf804700be017428281f7216e06ac3b5823d040a030c207858f0046019c3b487671d2a1f4c1cf83a10ad211c42b1841103aa304a2c7cbab17ea310460b85b5107915a601183a10ac6163c0ea8c0c83ef16f42ca8687078a17920d5c50503ee06ac6188c35004642ca0fbc17f17c631040108bb900ce089c3b480c31d2a408a0d5c17f0cfa06ac11380c3081e07dc7f28f810f5107de5e48bf50042431481041ab91162f245dc8bf482870404055850909fe01942b4805d02863cbc59f4143838e01a403284bf028615a4023810101561654030833d0666017c02e8cc304b204643dc80670ed21dd40fb8b23163a2c5c0d58b2683ef0ce419982f702f61c2c5fa8ba516aa105c045887b03ee22b2385c76f0e162eac3a78b4c8eeb04041028dc317411dbe60b8b590e9f105c44f470b86660ce418182e503560bdc5ae84171159050e0238b2f00be017400e8bf9175e050c5b081ab183515a67898065097e04040558061067a0ccc2b4805d04b2046444e880b216d15a678983eb01551416086877489870e8474681ae828f16f40068065067a0ccc0a3806d887a0962034c00d00ca02ac080850909fe16f4036806907de323c21f81ad8226234a034c04d0b7a00ec01c803d003604042ca81c7035a130c0348b7f171604340338bb90ed21d9c1138e950fa640847f2840f204a2e5a034c03d035a013401d801b038e040403487690ece3a543e98fe50a0a04342b4870b07422f5c63a840f1772089c81245698076071c08085630b2607545f1824b028d1416002856918a1051e2ca832b09ee17d4343857d0cde051c31980b90c69130e0d6804d038e04045c48bcf1862043403485e920b21d9c6208c450fa617d42be86a1189216dc403843d16b9104634687de845304ec432406d84520034032803b007200f400d81c717ea2e0c5e4859317f20434282806c8467044c21f4229801a019401e874e8157018408080ab04520f4c7d68257045202ac08083d31f5a30e41ec8c54845308a4600804d015608cc61c8023038e04040bf876f001a017420884c316d2019c5ed87690ece08f474a87d301863ef42078f088edf08a4055817d02fe1dbc5ed803b00311dbe05582291802071c02682331872008c20880670ed23aec74a859309860e8c0d8803902762e3a282c7691d2a3aec3d083a2898708cc61c85930046071c0bf841100ce2ee43b482271d2a350c0614411821a3152119c1c7020205fc01e842701863ce4113823d17b6300401080fb009a019c3b487671d761f4c0d78fe50ac61044641422981560184080817f0a0a08a400d8023004208cc26142298a0a270c28287e70ede071c0be817f04523b340028c5d17f2161c3ec422997ea1ddc0268b5d0206019c85b82288edf071c3b747e78a0a071c3f3876f808e01743b78bf88fcf14143f389c397f201340e3843d0edf2d8408190b30edd1f9e2c2839b0a0a071c3bb90b70fce0124114810300cd08a63b38f830fa620746b082288fcf2d5462e87d9809a20ea3bbc06111a6317407d85ad0cf62fe40268a3e8eeb040c5b04505821a1a140e387d9038e1752261c0c3047a130a119c4271861051e1e48233028d0f2627f83330672141435687090e490a4e2c283a0846717d438e86890cdd02ae0328061038e0174055820f02322d42114cc0118121d345fa40ab80c201941e4821300ba017c02384bf023202ac1148b6907ca2d82114c1c704520f945d78b2f17f20074045829284532cdc5da8c0116ca007404582328157017402f8047038e02ac59b8bb516d230045b282288157071c006804700be01740a1850909fe02ac21f414396c22ebc5978bf9028600740458c96815704042fa85a10b8215f402e805f008e)) (q (ReplayFast.packedGroup 6 0xa1c56750c3a1862422862c0150289430e0d3835f208e0df41cc8739151542fe2a487270e4a198460b50bb86be1b04316870e8d231ce43138690a17302840c14a8b84de0a1c54550b786ae1dd285ac1fb03fe07946e7502b86ae397a0d3d02b034e0df482350b38c521a52857cffd1aa7354c2be41a7834e40aa853cd0303e6332a4ecc6ff0e0215f2479c28713b1069e85390af0622069c740866d11e542be1af81a707323a04336865f0e7d23ce47989b29b530ddc6d448f392c223cc1b78da8a15b33540f38d02a1570a7417b50a7834e202e10d9022834f069c4058972a09733540ee8ccaa05f026c817480ba096202a851ceff0685412e18b904a8f730d5c28f87b8a14308dc1a15065806201f2831cde51a0d411e07d81a29def2bc40fe8b0096eb0d7c823480b9362412c0d9835f06ae202c5ba82d30d5e04c43bc8e7d1cbd202e28f8357066e202c73585ff1ded41862ed857ca0b716ec39450599dfe3d14122504b927609bc4845047837e165c16a503b8bce21242dd8722a06b16ec376503188de142a784c53906ee21340ab8f0898ff0dcc63f502f8aae1f9a816c05702e940ae0d38972a04703dc12c4da98436096474080c70c7e36a46325021837e201a80ac05700aa065a451c057114600440ba5013802602f2726c6ff0af931fe3208c7f1b53393483441a7871a069c6d44eab84363aaa808c3871cc12e963118ba4834f03ec808821b034e3aae1c38eaaa02309cc49d500d8a361064383500b81f606a20c0c13103013fa67f381749307018c4c14fe7853e048c1694fdd866e0b6a7e7c6e70e513ef616682409d57197c7554f2f8c7e3cba0c0c09b03013ed62958f9a9f4718548084f958f162bba5e4c35f17920b4a7c6c1b304853e1e31482428447088c6a94f85881219842fe4f818136061a7b1c70905b13d6e7fa842c9dab196c76a4f398a9240220a6c62502993cbe06390088ee3014c3b84f2d807a1262795cc0910b53ca61978f15866e096a784ce4d031d192e581864b031d3bf62a5865f1df93c1e278850108613bf607b90089db70db476d4eb1a0d23ac46324ef781361ee2723c4ef1c8d35863368d609dd70cbc1694ee78e02087c1a14c7f8a7631fa772c63f0d253b6e423885115d6302276ac5490e4d37960798de49d9f026c76a4ebf8a3e1c1a75ec37303211fbe07a87ee9d3f05f414f8e6081e3147c1ab8e8d030903ae07880ea9d1f03241b98c049d1b39f43bc4bf989f62fe2552ca33060e2a92688cd1105ad39a636382d6987b149c61e4e598bea090272bc35f066e0b0411f4de581da00626e1c09b0fcd36a614489ac81d703ac00c4d8585421ab23abc75701a535e616a82d7007e07126b0c3891d4d354e20485fc9a870a7c00c4d3f9cc20a842be4d378a4e0e9c5f684968f430d5428f87a117b5305e3728c169a6303c412e4405880a101c1124d2b8b861bc2422c4f70a1221142174cc387121bf437286df192d328e01e83fc992f363c1a14c9380763ed2647c65b0a920e1481a872899070a841a14c7f8192064263ac5750ae21bc2638c2a105b531865e482da986b0d7c61a4c5d837e090a62cc03d077d312600b8174988b1a9c2be4c4184360d7c00d8e69047d30f61d38428812f025c1124c39837a090a61ac24118630af41a14c258a9a0e2c3944c218cd215f260bc6df0af92fd62938bf49827119424b4c0d843e4042604c7630721301629c819098030e0c1a14bf9843e17f25fac3a71a812fc60ab8539031d2fb6280842897c718148304bdf837608525edc51f20fd2f5e59b81c5006a0ff25e7c7eb0a3e39f483f4bc9866e091a5dec6510cae15f25dac29d1e292ebe0d982149757150c21f4ba586be06fc32cc21b0481194e32986590af92e8637c8ee68bd307942f44b978b6231820aec1f302b92e4e0f38f84971f0f5c7474b8b87ae34c25c4c3751e0d2b862018ae0898716b42614b838b06436a0a1c59102852dfe00f90d096f303fc68a47af8b321eba5bac35f1bc910ce1f3843296db07cc8184b6980b640ea5b2c0511f792c761a98b1c960714ec581484d86e221325b0c53f20112d7629f8a0a8fcf0d5c3f34b598a463e6a5aac02f2041145e28b8f9485df16f41774b5187ba3f3a069c02d01a52d3602b8f4e967f010469f4b3b83ce3962573c54b15cd1c2e2d0870a966f010c7d14b3386ba418a260c20709810fe61fc8da8965f010c7ad4b2786ee393c429853b1606063c369814f09912c8e28884450aa52c7628e90a0962f3b047d6823e961f14ec4238e4f10a60644583c25320d12c0e1bb871895e70d5c28f878d1ca206146c28778909b14dc4264aef8a3241fa575c53b1c9e214c0c782e90e311dd628e877495cf0e1c07b819695c714cc2a84ae19dee10aa56ec7330f4929ce2a4838b01ce1ca4262874894d71d1c0bb4a3f8a6214542a84a19966a2ccc285416b82d61fca505c5230ac1002e045800a9387100c2958631085d234e2a888ad9dca1c6244fc38104b121ee2a6838b0e4920f632d80c490170cdc19381b30481201e1af88a905a91f9e28f81868f73061c3d0c79310a21c1a3b7c76f087d1dde318814c8eeb02840c3476f80ba3d123b3c5ff0d291d3e7a08c6a8e930e2c775470b807608f40e4458f883e108c285456982263e322b1c04d1ac1141674a8ebb1e59130e2c08fe88823) (ReplayFast.packedGroup 6 0x30c00c835f046a45ba8e6c35f046e06f48d951cb8b3e0eda62cc59f18b134f68de8aa781ce22862a787330349221620d8a50835b2a9c0d688a1213e09b44424d2b9a7a1c7c25c8d2a8103016401a8080a3933aa40c74c318a6a42040c742c7858e30c269ec6fd053a34f2441c44d0882220a8e3d1c7239207840fc8cd0a39333140f68d92a38f36ec67b81df1bb947164d384cd133d470e2d685d0a3831a4c21685e31fe946fe1e8857908dd06ae0d582e09fbb3cf4121824100723f726cfc59b1b3d46f639991bb8a9e06a2446c3e907de127c34986c50c7521f643e888c9a5734ac39451b39a860d0a51dc7cb0aa5234646883c11197427c46548d18a9e23424f2c103020e33aa446ca3b111a46cc4f24a3b947627e413c889a9bbf094c1278ddea3731acc8778f790b3a165c3494aa98bc6083c82283fc954f2aa42688aa69bf337346fc8d191bde37d46f485b5171d46de1b990c0a36b111c50e51b384ca09a443f4893a13e224a55fc5130a22143c55f51b184de24c2871c9a7099e261a734c2d70d4239a271bc1931bca0a7c71b4e69a1c639a28d7c273050623fa43ed1ad10fa218a0d6c283035934ae6418d2aa35b09cc13e8912912b23644638805112925f6226844712f931260098c4890fb099c136887c911b09bc132888c9d63214c727821b07023ac28d5c43f0a16119487b51a98a523bd4388466b8cd6097273bcb891cee2f8a8d3c0e904b1469673b8706a347165474151a18b4a1b22154c315062e0aa2367c5a50d9d07262d081c8a33f005c00a80f8988b311428546a98d520aa28cec59d0d9d466e0f08ceca333151c7cc514b8702452a8cbc543164d1e263c481d2a32b0d343835193882a2aba8c8c4690a15463e2e18f16a31b1684106518b9d0617d48af477786c61dda8c4c363068541862f09060a30f168431951859fae3a3a8c1c61b0c5a305a8c0c5490afa305c3338728a2830d5c8a0517f8d5611ac154517d860a450a8bdc3630c6244cc124514986f60d6c8a44da9870236a2795c36d1e5545e623686ac9d7f39f475f517790b61c6a8bad1710216043465b51739aae040c67a51719a4a042467a516f8dfe0a9c1a1516d9c9e214c758516b8f1a45128b4d1451cfa145a8b3c6290d31216e1ab885710b6302672f8c08a2cb0df418d8398a2c706d405c8242a2c300c405e515f8ae219ba8aec6250e19456e2f186989f9f0e147e7515986f20c541cc51578b7a15f28aac52b0c4a3e6a867c52b0c4a100c86751538e5620f28a8c72f06ba0e628a7c66d04b5440644f825d066e440272fc3571cbd3c3e04d8f0ea29b073417e8193113d1d6609981370eb1452e72788530c960cdc7585149843639ec42b87971d61451e33a8706a28b0d3c28c813b0309450e1b383909cf70d5c28f878d1ca239ea758c3771d61450685b8e7d17c52fc61b78bf09cf71f9c73d8706a27f086c811c387204544f63c681849f6f010c7db4e5f8f1a394472f913b85721de289cc5970d9144de1bd8398a26b004400a807ca267091412086b780763cda359c03b00720b4a2b3c6b70ace1aca610c663184144c60068144a25f0d8486c8714a25b3bec87c512b86c2423c894c2d7007e0b52893c03304154496397817695d70dc4575878aa24714ec1bb818ea2430d8436185290e2931961bb8c649d470ecc0a08ea2a23f00dc216511da1f200d4169511b8cbe402288cc1eb19a9445e2a680f7222b100c336843e954b2a944b951138b36165c16c511181ee4432887c63f018e0972886c65f04b9442e2bd85770de1442626d8463220f0e9c7514f5182ce3d42882c59d0c69440e0e082d89e573cac38d51018e3a0be2833c22120cd3f7e2778fdea1ff3d4402d825ca1fb1fbc12e50fb8a8a1ca2682d06906ee14ec68250f985a6438c0e24fd58e023f5287bc6650cd615f287ac12305ad43ce23184db21e3149c1d38496a0cb059c0b08018834f069c8789064834f069c32f81a701f6068c07b825ca1e30a044d64c838dfe320a877c03900760b62765c5271d9543b61c5854d0e52131c3a450eb8bc61a5a874c46b0a15439e16b90e321cb1a8c3634dc9887e10246e4464b8a760ddc72788530c95438e16985a505ad4386204843ea1bf017c0ba5013880610fc3289012a1bb17fc7cd4c01853a300286cc2d50b4235e286bc39906fa068a869c52b0c4a1c52787c5ff1e1d434609f8de4a19f3e6c21490cd807a3d5a864c547032d3d167a2800d1ead396e72d8778834f069c49d82691245430e2938428a143170c3765065834e248a82dc55710b13a367468bdaa0970dfc3998398986b0dfc61a5013887e195c2be909d0b4610a27d1c64f1f4530d63998ed4959f16e482d4a8b9cda0e4242ad0650062404a348c8231031069e0d3900a85870cdc1618240834f069c1af8691062e06cc42a837b04360e6473582410c621c2416c89098ad2096242ac1a706be1a4418b81b310aa26b413b893a90ab1ce4313885507311a46484869093071bec1af8c35048213dc1668714921303ec0d1880b86f6202a348c9090d222a2a479c35f057a4282348c8f3034e0d7c07d87390c4e053485d870f159e1aec166821f04863cf4018857d0cae1ce434885d91306412a7dec3bf208a00f411f4acf86be3ef438748f39212069c1af90c306f60e6439787390436096407b88f31b52))) (q (q (ReplayFast.packedGroup 6 0x5ec04b86f10a9e10fc34984f30812102c2de85e10afa27b43a1835906fa320c12e8224997714cc4df416f9aba05bc65ac68b1ef1224e026883e8e3f03040d58ef7112506ae78181ab10bd05be6ae854b012e402421f869309e610242de91b50e720df40608cb50bd605bc2cd889312fa1c7a65ac54b201203043498d0702be3fd41e983c1238a3c0c42f8d1503f633e46718cb516f232ea68acd491bd2346468a8df6a36b16f4378854f13da1d0a87cc6510cae439e29589ec824f049c0a24807a08a201a7eec35f1fb9025e21e8096a1a30db45d040978a9e025c0d1429f80220a7c09f90f891530f2c84e40979152357404b90e721a20852873c8a921b335747bc4e3784a224ba454c0970d1a22a420190c3076638da454c54f0de2025c34691210e860d640768d5d21b222a412181bd1c6d22a605e81bd11521aca86cc0971aba436410590d1837238de8688e36a1b303dc43a8ef7924e09e413488fe96db0f945b64ec988ce36aa6e6c2a11b99350e1ef8e00980305ec6004b758c4e448211acef703f607fc6114097812e08d42a791bb1d921ce41cb81a301da03cc7768f210b7a18a41af88a10bd646e46a18b749d9334bc04b91bb0e720e5c11a80ed06be35f4764909f975e3de6666890c9d931a3412181bf1f1a37d62de85ea9afb46e405e4d23807a0ef266dc5330aa533161a581869193168431d48c19192110446048c3899e21c244ac5ff0035224e44a8893213e213c461855716391c7e002871f13e208b41158d229107444c7bc471f83de07c466c4423910646d444043b79d820edc77485a305b106ae0d581fb03fa33da0d5ccdb03fe37d204bcd5d046a153c58c81a903460d6439c8423012e06ac38f88cb8d1a084a38fc42d0f06082a0d5c0f301da14b4109868d0bb6178410581b91bca350c0d540979aba153c0d483590e72108c0d1819301ee152c1c98b19046a139c6be88cb012d108e8dc8f56812f100c33888a10d1a188430a80971906427436383cb21b23314211871f1d92217c781d1db19d6042468f4ec983fa3b226bed1e51afa232e48690e7119535f62a784e70ce20aac0b7868d23961c7c8f38e1919d635f46ea81fb04a216d4781416f8a9e139c3498ee123ce37bc6758e011a3e385c0fd816ea3cf153c27391db23793e862ce8fa10c7547968dc80bea3c7165c2cd82d4a3b704340858cb4a37b476c45f51b783ca07fc6ee50e784de09e448950b58b320ef2854c04105b129b64d084cd135108d611a85e314da0c5c1094a6d8a9e1bc411a85e30d2629b43a1861f207129b60dc820e91a71b4c4de853311a615441ba83710ffe2bcc53649f3940a46dc4e342c386be0b0a4f6c361211e1c524f1c4250a5927064f189f313da3c244e0416f883605ba84cccc521cd40c629988d29ef307147bc4ccda16a3b240f381fd19993b2685a8cd303c63372726c52b0851331614f90308c3f187c31283be846b0f041e1805d087610dc2a781a903462c641ac8739072e0e4c07681931f26471411a869307fa167c4208ec91a860efc790909d0d464362420c01121320104021852d20620b4a11acf9301da0f041e1805d087610dc1e9868d0bbe3fd44208d4320c606ac27a852d2366103c2168f57044e08d47f48cc510be043400280ab1c01331667180ab198906ae21d843721ce049c0d5881190223932420c01123722284296903121ce00fc420503186760a848184fe99fd233440ee8cc49fd307c40f28d929ef343e47bc82d89a7b1bc42a78742984b07c45dc4c1786ee0dbc4b446f18a9e196c39986f1182e34f48de8c2500f63fa2612c65b0e663fa432d8549087e102c204850909e61404804872b0bc6309434983fd215203e2863c1410372431c8ec51e186a60d5c49451df830e1f9c8eec353125142a60d990a8a3b7110446351d98282475e0dc8044a3ab1acc06150d58d7a15f260bc65b0a9246f469e843f0816102428484f30a02402437887330a9e305c612865b1fd329cc0d24d2b8b7a3fd47be849f028204fc27283cd00313096395873307de0fc43498119034a30947f4835f047234aa7f4c88d0282030a60bc7330e561bc48de8d3d0a9e069432d8549087e102c204850909e6140480486fd071630945398749078a0f041648c170d26473484d863b06be323c7f44c178bbe3fd424c813f182e05d2840c0b5003136ae14f8daa9f7318ec00c86c5027e127a60bc385182e1ca2249c5a109253d6e2b890d49e5b030c0a08f2c9e7b14d4840818c9cd3090c1208f3d066e1aca50acec1142937e636282d49b9b1af43df4ca3966e285624c82d1092d22ce09f801881f30ff41d383ad0c75003e007800d01f111fe243847e913b285444e828304de29ba44ec8b304da227250ac88113f609cc50a4aa788d21b7426448a19eb61a4a378c65b237a15243788aa72011210687282d48e3f37d466d8dcd03da37e2378c6f10cb646f453988a08de3196c8de8d3d0a9e1bc403d85e302321a4c62c90388de3153c32d91bd1a7a1ccc3788c2503491bc632d87330e56152421f85090812102c1e183c507823e4c37883f30d2601dc37e871f108247340d2874905923bec16c46f1823206941c58c250e920b247dc8ca30de21a848e782d899470a7436f8e690afa0d7c2ef8ca30185474e07381a4a3a31e3458e51cd8b42473431d51cf8076) (ReplayFast.packedGroup 6 0x11ac09f8dab093a053c35789bd031a276c3bc884f0aae0e3e4708b1d13a906362998515031a2c9c3cb878b15e6477c49480a915890b1616a82d3071e0b1429690e4858b476445941ad8a2a16f42f59113026223dc4de8c6523c2326a0b8cfe9138d030e1ac8041118604641c980c30bfe006c0b880af016a18543108d3904ba1dea0b8c0c30d1a01041c9811903321ce41ac88d90de206b41e083fd076a084c28a8d230bfe026c14f8171199a42ac4e08353030e3afc51b41ad9a463d6c4618d3b1fbe3eb41e882c5175646e46bc40c380820e4c08c88c31a763f7c39c835911b21a4c2de80c30bc617840b786b30a5e0ef46a08d2323aa06b41e8452f808204641ac86930b7a236439c8fdf1a76230c1c980c30bc205bc35985e30a5e0eec162452f808204641ac86930b7a236439c8fdf1a76230c1c980c30bc205bc2f1809b080640245d5852f21c614542a887ff0f1a061c57991dc81871a4c7fa8d41058a46e4061888313e7005c0a242c5892e126479682c502fe344246cccb1119632c4346804111b203a407380c709961bc466689c78a2a271c4f989c506ee420a658c6f10a9e32c4020869311b20374071854f06b2354c2ed85e30bc2139c272846302de057c6d580190d66431a6a9c35900821a4c46c80dd01c6153c1f78f931bea0a7c88981410031236602086f10a9e34ec08c88d90d1a0fbc7d9815f1f2632c42a18bab1b560d64804840b23aa0a846a94d7d834a152c804843f1af3102c06148d9842601042a78f930d2604647ef86f10ed635e43a183610e120a7c8978cf921de0a740d288d921be418a6bcc0410a9e3e4c349811909961bc41ac81990726230c2ff801b053e026c28a825d199a1dec4e383431906154414e87ff0f1a354c4e08d5f86a6061a6a9c54311b2372436290ee938f14cc29a89c69a7346cc64183cf0af9348e009800d01852a2e5458186917f22fc31386929a23024c1a14cd18b32348a4ebc5330a6a14c44eb4cb18e8644847c94041808234ba638ce7d1009316657987e7066e392a5fcc25318c9286e0648ebc93db27fc5028f0913ed278e08180ff020e32ca46ccbab079a357a45fc8bf0e85230e27e8507087d22fe3458fdf0b7a1a346388bf913d92276086810b196122262a18dc89083017c1e848078026003405d450da392154a1dac59f208a0efc7d090a8875b0f9445f41f997560f420efc42718b106b62058baa82df0cdc1508d5281f3230c435409783f2077c6eb4041812e1bc42a78041035a05bc1d68b7501f105be0d6816f0d1201042a5817b0de2153c1d68b750e860e5c1af843507d2430c66881bf177a1bfc15086bd09020b5a1d6c54f1f2606b60b7868b035a427c02041ad875a05bc02086890ca2195c32f868b0c7e025c378854f072e1d0c5ba90f913da423c278850d1fba06fc0d98bbd1b0a13146838365035a227455483b51bee2e821d6c16f00820d7c345854b02f6153c1fe84351a72201c1d68bbd0dfe0a8435e8d10900f05bc345854f0de2025c02086890cae19441fe84351a722ebc66683c106be152c0bd88070e720df46838841238a217c77d8f0313c64262403c74313da423c29588068edb15f410f90ae876b286c444416f812e0104378854f02de0ed43b6874316ea3e4a1dac16f012e152c804804106be1bc42a788d916ea1d0c1be8397076933461af8e6891b3025c46c873906fa0e5c020816f1a0e334484f49e593ca353a668c05f06be152c804868d17a610fc0b1840b003235f461c4c718c4e16f45efc43f09e610244f64a1b940a09cc50d4aa9a36e33dc0f38cd0942b419468348d98082152c2a786f10e86025c21f84090c4e13cc6f486270d2616f4847416f812e152c804804106be05ec378854f078610fc27985070812102c1e28a150e720df41cb816f1f260fbc34991cd1ffa0a8435e82d482df153c37880970082152c80483c3087e13cc2838409081628541be839706be05ec6838739078a0f0446c816f0d1a47341fe8fe7075e006246cc51506be2aa46be91c51e06217c666868d048a0cdc43c85330aa21ffc57988d8942b1d0c31389ec81f31db43a14041812e010407c854f23761db61be8d070976139238fc57107a1010604b854b008203e438f86f10a9e1d0c1cb876d0d1622361098f788edb153c37880970a96010407c871f0e860df41cb835920120ed62a58d07087e1404279840b00be28547f380190282126430f82d3076a1af414e8dc921bd1c7e89086c30a521894344843f0a021db430f40f98082025c2a780f88c3f1404279849a81f3152c0d483590e720df41cb80f909b61c7c3458d070c3e341c2ba8bdf152e0a7c76990de8e3f402421f850109e6102420583ef078a0fa4446869302823ee207cc54b06fa341c1cb873906b21c7c21f816f08121a3407c471f8d160ff41d683c10c3f187c35e8bbc8c3f084c14f8d79053a437a0b7c54b0d260f0c21f85df07d61404279840921aa125a020c54f1f2635742a7809702de0104344854b087e1024804868d23760d6439c837d1f4218ec2d08bdf0e3e3c5416a40418d12152c21f840920121a341e190390b3e18ec38483610c3e41140208c71212137de22691bc9bd30d8438a4a3b94762162456c8ad0aa5352671f87fc9a3314cc7fc4cf9865e0c9416a416f9aba05bc67c8d158d16084a67cc16f0a96)) (q (ReplayFast.packedGroup 6 0x1f4c3e1889916f5022610181cf03b61e2469c88171d2a400401a83350676204c17c81490b8202245c280cf17ee0fb42e0850709fa210c21f40cf89222ffc6be88c281131704605805704ae3ab484b83c70312022403f80fb01b22d5c12980ce82930cec19a820310260be401a87010dfe13d42818d790afa2fdc2d281bb181e034c5c28257024612ec0a448138e02141c1a084fd09ea170c7e2918f1af22ffc2d085a517ee2fec6038d53181d073e0ed82030f1234e440b8e950fa61c0428386ff068213f427a86fd0002073c2e18fc5098e13148c78d790dea01ec2d282df10262ffc5fb8f9f181d204e59d81d30496204c5b38b5f1f3e2dda25ec4bd0dd5073e19d833504060be419f81cf154310f412d8899822a207a0e7c89903b6080c3c487d3067e0cd412c81cf15422cec5bd82e716b52a865ab8bfb020e24cc03d8862839f073c6ce489986760cd410182f903b61e243e98701067e1bfc55082591132367459d825116e617046bc857d16be16847438b6f082a2d8a6cec7010dfe2d5c1298c0b0b8235e42be8bf70b423a1c603841517f522660ed81d314ce2d5c03d8bfb020e2262550c33b066a080c17c833f1542233c6ce8a669543092c19d833504060be45508d9d80f6207a421c3cb108535f61f884bb10851e2640a87d70406076c69c87889af31c0437f85a70af9354e2c48475082a0e723c4c20704061c04283834109fa13d469e8c3b0f1232248c78fc50afe16842d28c6f1902321c23a839d082a315a3c4c2070406300c61181db0e021bfc19a833b0da616dc17382f91a9215f42bf85a10b4a3204643869d0f1232146a98d63849e10f45b54d5398060b9c19f8335087a0964497478984a217c43c44d4998060b9c19f83350b82096c71b8c849a7b300c6118701067e141c37f834109fa0cd427a833b0b4e0fb48c7857d19120be42e082e704b632141288a669a731c0437f806b0b4e15f42e085d38baa3b7c3428c5e80d701ac5f98c190b6234e4724406b8e021bfc035857d0b5617042e98edf1885174e2c285d280d716842d2806b0b62301c60786811b3901ae0358da3192934e63428c1c9a572ffc59d8b669a4716142c18c46938b0d744e24d15845a06ba658c05103ce093c6584d118b462702686c4450c0a024a67bc5b9041d338e2d885d2996b36d424f4cb18b623c8a64dc641174131861aa860701251f2e3c68e510f96212e425877897bf100c76346b7859a1ada5c5d03d1a1917a600e85e88d3700740f2869a95ab008456a4825809a0794033480d883600a4412880c964f0aec6b14b0f899a28fa562c307121528ee2998a3b1ff12a2e28084f3092d231654588bd08822312545c44d088e2aba508c99d135a13444c248ad86e214cc45649ed8a4e125a4edc44b08a222ea4eac0152261271e2918fab0ac1271639d87109383148426c8e5291b30d7c0d98c6091a70a8487b8f28917f1894395870c91672c641cf48a186ba1ce40a6488d8c561afc38a4883869e0612408c37520611dee18a914c8ccb147485c464d870e3a9a324c1e71715050e01581428bf703bc833452f854e45e2111c6650445127619e801b0bfe0cac1224365829e28420dec05b1e3d030e2d68fe28127144c32640418082153c24e8093037a02cc05680c3022606941c18a14818701042a7849d037a044c049849d01860d94345831d0366083a1b2c54f0de2127404988bf0e85024e020852f01ce152c2a7849d037a1bc43a18f4106c20d946008093222208942fd90e086cb153c24e86f10e86010429780e70a96030c18e83650d161a342ed8bde86cb1274061831d0a9e010429780e7037a0d943448d7d0076083a1b2c49d01860c742a78f41008214bc0bd81bd01360c0c7cb86930bf6083c28a82c706ca25dc30ac34b151514be2a781a5093b0e5c06142d183e607746eb417182fa45ba061c0c302e21a2c84f41718082030c0b8854f0de21ce445f8113037905c6378854f02e21d0a0ded1d3023105c602080c302e2127434681bd02263e320dec04102e2044c020817101c6127407480c306be1a3430b80dd018e06643788243048a0e4c0de83370a2a16f400c876d0bd611b429783c105a205cc6d591c48a5f3b4c85586a121e90b46236835f05a2234c6c242d188da0b44097814f1e7a23da24ed09f018505c60618eed0082030c4618119072602cc056849d0d2616f41af86170eda02dc3248f3f1a763f7c0cc86f10a9e14bc30a85eb078a0f0477990a5239e47147f390ab1fd205c44e28ddf13d9185e2cb90208c2b125c36286bd0ed914be7c983ef1a5512761af85ff0c2e188c11c801b1a710b161b48b0e8187030c68a82c4887714cc6a48550876b12ec42042c5996a030a0c6c98b099e26aa061c0c30082153c0c681a50a96039c08c843f1afa1024877908f0e1216f434941ad8a96039c804418d9a7a030e061868d111905be67183d719ed030e02080c3031a05bc08991c082df01040c686930b7a030c21d80e306b2044c34988a100ca3e6c21685e109e213d42938f9d02de1e0c169418d80821a4c2de80c3018e066439c86f1031a177c0b78359124e23dc4de8c650f2e1e345798b1d1589063602086930b7a030c07183d1087610dc06e80c703321ce41ac88d90de2153c0898065035a17840b782c503723b0400c846b031a14b440882e0831b) (q (ReplayFast.packedGroup 6 0xa4c17281db0b621e9c40a87d316762b7c41782f316223e2c57284bb087a2a1e19f83350dfa096c5848251151e1b64543482f83a6094441742f395420b7c1798f5f15c92a8637e814a8f4f0a4c04482e501b216c40ed87a70b9e160c1788b0c8f532be41f08afc8f4f1a1457c448f8b860ba625c86ea85270ba43e9881501b216c417281db0dfe1bec149848f0f5203f66bc80fd039e0f94829448f85e2348c2d88ce30b9e0f9c1ef867b091d1a6e2c283df1fd90a4e17487d3102a1eb47c180d90b620b940ed82f1052635e407e804d0b02160c0e78c9507ca1a6c1f48fad168903f63d383e501f91e9e2e08fdb18bd0a4e17282f105d21f4c40a87ad1f061e9c74a80d903b6348c14983e507be30ca149c5b10ba20a4c3428c32852716c42e8804d00460a4c03384491076040c38542e9809a03640ed82e907ca2a0e59d8fe50e17317c21e8b6285e31bfc37d87a885d30b9437f86fb0f52076c06c82f10e160ba402681db01b20bc47f28b3b188629a621e8b5e8e17348c0ed8ce285e3013406c85b105ca076c7f282f118be1a14086870b059a0b2c6508b990b06007c242c5d1090a2092385c04d1fca169c3808507068213f427a870b231e3292385c04d1fca2cec5b986ff0df63e2c5df805d0e162d0434d8f83103a2e0c8d08ca08e170134385809119223b345cb8123103a2e647c1801f00cd1ea616691a088b30e5c7a040d994d20b9410280891602300c02681db18ae043454180d90df61bf42da82511fca19f480b87a9071a1f8c22c854f0e863232541c2e5040a300c62b8701067e1bfc19a84f504b22dac461824f0b8235e42be8c3b0b4232046a08415150529a6172820501122c045348a8594ce30ea534c3d3150a29a2546c67711152a1676087831af20b941028c0301122c040ed84f50a0629842e08b2f059a0c4c165849b097605cc272819316c129a66bc85a705ca08146018701067e141c1a084fd066a13d419d8bb7231e17041808c8904b632141758e3694cf0f6462b4a61844e35e402685c1190a298459c823d1902315c33b810d111529866bc85c1190a089c0268109111619f462b48438b3620e638086ff22ad20be21e8b089053007400f8b1a9027169c37f86fb09a9203e7c48f328f8735e42d387010a0e0d0427e84f5231e17043e18ca50ce6000a3e1cd790b820e6c3e18c9118161604026882f07a60f9c3c1848f03ae122c5cc880f19411f0e339867918b51e262de821285d3013440e8f8305d11d5620d83a089ab122c363448f986e31dc178c5c11af10ba61ef8f8e85cb022410985bd0112084c2cd89d8840f1bec37e855f0e7d033e36c8c2d18220b945e140c38dfe1bf481a40898112033c0618fc50b8635e40e8411b891e1b1a061c0c301120f4c01a84fd0a06016408d84c91b7e40dc461411b8186033c044820303b601641e98035067e141c19d85031ff601fc07d81150132006408d812f03ae081c6258bf7165a2d7c2d78b1e840f0f5c5d88bfb183a2cc45b1805305e200a4045875483af169c59f40c381120f4c10183350676015c26282f9018612ec6be8dbf1185030e04480cf018607460e88c3707ae314a0e8c3db07c230ca061c20301120f4c26280cf03b635e42d585c103a22ffc60f8c7b18ee0b9c33d825103a61ea43e98829102a030a0e8cd790b8202241e98203098a033c1f081d083ab298454682671555074619f833504b60cec17c8c6717f6307462f82e71c6d073e2c18c628293015481b40cf840e300c04482030292033c02c83d3006a40dc6018c23176e0b9419d833505ee0cfc12c88c30e021bfc27a85c11af215f462b8c3b0b423504640841514d1052602c8207180602241e9803502921ea47b581cf03a22dac028807f01f6045c7e68b3883a3080c04483d3098a0cec19a82f9067e2a820e7c2071806033e12880ce8293081c6018203184602241e984c519120b9c2db81db16ca074c5b5825101b310f464240898406081c0ed833506761e243e980891846300c0a48bb701b23f141f88c8905f235241da40d98112081c0ed87890fa6080c6118c0302922edc37f86fd039e2dac127805116ca07443e185ab05be036464441cf840e080c0448d3d03b61e243e98c2318061c0419f8507068213f419a84f5087a096c64285b504a2074c0e782e7231e32220e7cc85187631bc27a85030b4216946408c87092e11d433b86931509052602982e51fca0744067cd63190902263c487d30406076c69c88171d2a022406785b1167605240e780531f963f945ad843d1851073e5d48b4f1766073c5e187010a0e0d0427e84f50b86463c6bc85a10b4a2eb45dd8bc11aa62ec20a4cb3b0b6205245d48b4f1f8a2f0c0e7c2e703a6094421e8bbe829316c47e58f8b1f8a30b2067c089174e080c5f9833b066a0bdc0ed87891a72206c3f88839006a0cfc27e8503019e170c2e08c1104b6302c174814917fe1324732414980b20fc45338253206e2d5a067c14900b21c0437f8d790afa2fdc2d28c0f019e3044174869d0db6128c25383d107e22ffa067c6ff0dfa1bd47e284a3019d052637f86fd0b5616bc3768c10819f2ffc23a84d48113076c1018d39102e3a5404485ab0b620522044c1db0f121f4c37f86fd039e022459d81d503ae092c16f80cf0b86036626386f4819f0b7c10180cf11322d6a067c1db0f12) (ReplayFast.packedGroup 6 0x16ac2e08c03190a09440e1447b8002008c01485c7039e16147858e95102e01f423d8a79098619c48e1447b8b0a01f40e78ce3180d07162e381cf0112287403ec843000207fc0f28c028003210c01485c7011201f40e28001160a2bd43b58a7909862b6c33885ad08f62bb2000c05900020bc4261856b167a022480c456b80020bc42618585005235dc74a88170d0a073c2e685678b62301a261c0290b8e022438086ff0ed6168453c857d0ce216ac2e08b41181611ee0f38b8e85e31c0437f8c3f188616840bcc5c10af9000601485c7039e022433c8001187e1dac1748b2d044e2fdc0f3810b04a21bca000c5ad005219e40e780890b0a0bc42e688171d2a35dc0bc87d500021d5482a89f682f3022428384fd09ea140c5334001839e16b401486790b0a173440b8e951aee01640448f9f000228d43b5817916490bc602c8035011234ca0e2c07d0052171c0448701067e1bfc19a8c8118761dac2d08b390afa105c60185c1190a096c128893480fb073c04481c505e200d402c847b187601f408a8b6b022e2de459c447b88f6310c01481cf17ee19fc2c08cb114d111ee01484150cfe17fc2e381cf01121c0437f84f50a0611ec2e0857d0b4a130c607856717fe125c23a8abc8acf303c02c84f50a060fc48218b85093e2ab2261c1e70b62105433f8581143a17441f88817102a206474a87d30fc610f46958d5308aa041c5bb447b98161a4c0f38a2a85e307140148b0116122bd45768649087a2b7a0e2c029038a2bd420a86750c7e17fc2e3833f066a0b2c349825b1501071601486750c7e17fc2e381cf011200d402c847b0b021a4c2618415101a2abc1f885671eba071459a85a505e22d122b3ca2b0c7e0cfc19a825f1502094c54344c38b02016433a84c31eba2d7c6588bf6898717fc19f832d048a2cb420c822f14b10bc61788d52838b00d404481c5044e160401481cf0ace2cb420c84c30d2217222b3c0350112071411385ad0b0200a40e784150b92208440b85d688f700a433a85ff1876105461d863f0b8e073c27a85030d262abc1f88c6f08f61694643849708ea2aea23dc1cf0b8e2abc31f8089066a2f5c6018e8104a22a02178ce95102e130a165c25115d907ae793882483870794084804d1ee9034e7cf8e851e0900a60e780890e020cfc28386ff068213f419a84f50df61bf42e38c331086315c0e1802918b616843198ffd231e16ac2e08bfb04b6319c62f81e704a21d3450289fb102a0f1c3e989ff0db2074a014cbfb03d6318c61985c701a6210c62b8585039e0b2c40b8e9500522cc43408cb10ad22d8a165c5b10595034e4218c570b6216140e78b8d01a63a5440b82cb8d0217320f5c84318ae30cc0e780890e02141c37f834109fa13d42d29055231e15f45c685ab0b82317c33982f118ce2fec2c283350676307417c81eb05ce203c507849115f20fc462941c38b8e070c59882e90596316a174c7010df62322165d01b1865070e4218c571866171c0e780890ed600ec0e18c5b038a0aac2d28c6305d20b2c5c6847b01a615ac3ee88350ace18143038a5a85d3210c62b8089007607142d28c630ae21dac62d8c330b0a171c0e786fb15561d5c48786ff0dfa18041748c668c032e0c34e85af102a180c4f486010e95180e301874a8eaf318c61984f50df6140c629849708ea28a44f5860f145d15ae2c280d30eae3a542b58d34955707f460e4aa18e021bec3438632950f2dac0f38b5694f31c0437d918694cf31cc3b58a1894c3022438086ff0df61dac2d08b390afa17643194755811232543b58b44805300a43aa4a35a0322cf24fbcb950ed62c6a01fc1e703fa2fca004c03f001120ce12889fa8b8f022428384f508561dac21441cf87a6073c34d85c6905f0944500469b81123dda0e7c69b1086073c61d85f19086300c0448b3703ca29820e7c69b07ca0f9c0e781ff186635e42e08bfb18be35e42d58fdb009a20543e98a828b9317c43398610839f1a6c1e987010a0e0d0427e84f50afe17248c78bfb1866022419a833b1f6e1e0c0e782cd09160be460f8c7b0f4f0b9c50945c78d36210c1e9808916022bd459b8ec10f4e17242c085c7160a18a451a47a78d362bd42d38aed1af2170458484fd09ea1c042838341231e2c444218b0115f20f4c3c184711af216ac0448fb705560f8433c8afd09162c3434e86b51066205c0f385ce85cb2c24576833f066a096c0f382e48d9f19ec0f3805111151a6e34d83d707be0f4c0448f7715f11a6e044884314ce2c041e98f7685cb09444fb42938d02316a06cc0231b6d022604481db05ca03641498aed0f4e2fdc06bc3df01ae2ffc1788c0f091e30445c188171d2a1a6c238882e891f1bfc37e848e81af0f7c3808507068213f427a86cf1822463c2d085a5180e303c34080d716a11b3e1ef858500461bfc37d85af21b6124440b8b851d2a0b2c34d8f9f08e21b3c607482f81a62e1416580868f4f02241498aed01b2076c5fd82f3821a0f946bc85c11932302a149c1db011203642d8829305ca1e9c40a87d316762b7c417881705e22c342c182f315fa29e41f08af894f32c3416f8a8f16221a7457e8e950e021bfc27a86fb0a0629e46bc857d15ea125c2d08475160a3fc45638601073929e616f8a8f16220cfc19a85c104b62c245438251078e29e2547c6ff0dfa4282179c0d90112)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a3c65787ab097a0b94617800117de2c540fa8c1504221e9a3d5cc2f00022fbc1728b150f5632bc3f48cab056e20ac60a47e98b2e20e23d5c4bd01851b6e1ef8986897b0cd419d82f9098a0bda172c059185e0b9436d87e90f561bfc19a86fd06760be417b85bb0979046e00086ff065a1bec19d811a8fd300045f786ff0df60aac15b913919551eae36d82e500020cb437f86fb06761eac08dc597023644e23d5c0c3195e30bc000832d06760b5460a82e715211b6e1728fc5195e00045f78c2f03de0cd419d8c15041a0be43d342e585ca305234ecc8d06cb0f8463542e585ca0cd419d82f7151e2f1c63e800117de30bc0f784fd0a0632bc26484a717a608341b242e580022fbc61781ef066a0cec17287ab0fd2131465782f90b6e0b9c7ec87010dfe2f4c2de84a30db61a7465585970af90b960008bef03de131465785b705ca2d94653843d16f929862b886ea910b0cd419d86d305f23c42218c00117de077460a4231989e32740008bef067e141c19684f51696091c218823111090246122824101223aca52dc37f21f528d619b832905a528be0f9822b165528b637d86fd0e8128ae057908094530e940324a0580223d924ffc9ff140a347c20a8d1c940b106420d8e0093ff385c69384171c151f4628a8ae30fa227da4fec0e5070e3a923cec3870f3927de1a583a293d707c4584483f86f220fa4edc3111da527162998b8891931144462c375193522f61bf915091270dec740456b8a6615aa421c72f0f4920fe188900e90630e5c10a47858f0a07bc0f981dd1b9d20be074825c905300045ec8bd108ea2f9a3aec75d0e0d2096000822d00091d5619f8754904307c40ee81f319a5206e000823e902703940b547f1840a0e6208dc11b05a5174e1ac85d28fbb371c0f38d9a8fb30dc45d047d58b0a00bc0f98fe08f87469483447c1822601923abc0b71d691d5600082408e9f41f483d474b86a608bc0c3447788ea11da379c001067e0cb412046b781ca06a234dc8c5088a276a348c7d1072119fe3788ed48ceb47443ff46739dd60e62301c3630c4e1c3a300c5290e72189c83745f18c4e19622ebc7390ff5174e1888e9a8b8f0d642e345cd8b6e07622e4ce6d0309171e14e831105ad169614e831106f20bda2c8c375087515de1b690308adb1ffc72885168ad7111c2a9447788ee35b22b2c1f303ba3772286c37b1855135e2c68d14898714f42b0449b870a4402242c5450a1511ee29a836f0a1911e66388b1c88b311cc27643a386da0e421a0c3570f1a394480687e6861f026c3dc42f38bea17e412f42f18ae215dc31b42e585ce09440e942cb8b5a32c459d8565171507ae2c385d083af0d5430385130e0d073e20b856c81fb1a4c1218a54811316441158b0b1fed02062fa915f0c65002601783a2800714944e24001811200042d38fb70556000c0048c1d010211c43808507068213f427a8bfb1e32463c57c882b18cd020600180811086315a040c003000235e404085c118bd0206040800318a6002460e808900023edc15581cf0c7e07f42e9881b0f821fc418784d7071a153c3a740098102000c629808900023edc2d384f50a060b340048c6309362e3423c884318ae28b40f38bfa8103000c07e808118c503f640980008103020400080891f6e0cb419d86af03ae0b5a040c01f000631aa014c3571cde2ff2001c00300020fb434d4003800207ac2f8800103d607fc17980011af21a140448fb703d6169c0ff810d09fa13d438085070682463c04082cd005216ac0e7804d0006019c7c1881d01f907ae044800100522cdc1138d79039e2c143b588430b822b6c5808aed0d0a2c2408581e705961bca040c0011af2169c04487010a0e0d0427e833509ea0cec0408af11086463c2e08b0115da0be406bcb1105ce0b92040c0010be2043401480890b8a08d4040876b0b8a00046bc85a7039e1c04283834109fa13d48c785c10d0a035c85e85d2810302240008b37044e35e46138c070b821f0c026888b1921007e2af84588007171400085a7039e022400f80810ed6000c5ca883f0012309a040c0010b4e073c044801d1052002406b4029800235e404485ff0052210c0408b010cfe2c0419f83350b822bb43498b0904b6079c41740818112000459b85ff067e0cb4040824481b32d5c5a782eb16f502060448001166e0fb404080b71d8101f62238ac2805317fc03e802881af2ce45928b4911262ca203ec0011af2210c2e086928053000401485f080d7013408681e5151900a601480610bfe00046bc85c50cfe0f0c00085a7039e022428384f50a063b043c18a21085e08d435b800909a500a600083e90bfe00046bc8089166e073c28384f51d8210bc05b88430b821a4c08686831179000603e8843000200a40e781eb0cfe16040358bf7196201345af883b087a310a035c02900fa073c000884303d619fc06c8e95102e2e5c0ff80d700d507ae61d8c030046162c20a810d03d60e8203ec843000200a40e7807d187e3204011858505d3301c0e2c1ed0b620434342848480fb01f442180010052171c0e780890dfe1dac53c82e91ffa17040e2841716722d0459285850fb107164218001039e30ec1788bf7009a20c203ec5c701120cfc19a81c505e218fc03e825b17ee09444fe41c5838a210c00085c7039e1bfc011847b190229e41748ffd14c2) (ReplayFast.packedGroup 6 0x43451088810d1208ca0e2c3d70b0a1a14000833f066a079c510868904b627ec1288be5161200bc0e2402d8d0a00045e88587005a08ac5968bf7045e2bd4145c3e500420712117c03117ee016403f80fb02222d7c5c9838d145a1a24461402d80022f440f98685005a2bd41f280211e4a3b72016c33f065a0004016823f006208bc6218bf700b201fc07d81110d9e2d7a117c689045e08c638086fd0b8219ba117c33f066a01b2016c685005a0cfc19a8a550d12310c5fb825b04a228f2004c06b0056000419f832d048200245e88c3f045a295c61d802d803e0742004c4f50a0e10a403580010012162c01685a9045e08c4340828b000a209401781f3110e3b72145c231082a0f5c558423180020cfc19682410e021bfc5ee8c57045a10543418a5902f21a4a117c7010dfe08c2016c06b001213d4283842900020cfc1968241045e00b42d785b105162fec20a8a51045a2f2a145c3d703a2123c633422f8056000419f832d048201ac5ee8c57045a105452881e187aa007c637402d8b1613d4283842900020cfc19682410d0200b41eb83df000a209457c802f03e63b743cd879f0fa6208c117841b16623dfc0f08b62845f20947e4870b03c32d945fd402d8d02162c00081e1000a1054528822f164200b40ff827915d2045c45d402d80021bec2e88fe1102e00b474a8b81073a0b3c238863c83c31a042c5802f045a3d0a004c0010df6316c5f08c810d0a00bc2c981f307ae07842b38e49102e3a5475d8009036211c4155863c83c3320400087010dfe16a464a81e1046316ac2be41e180022f842c986fb1c92205c033c067157102261178b2080d700ac380833f066a1bf403585bd087a1a2c12c866e80d716f400f806b055a3df419f833504b616f42f5857f00020cb412085ed0ce213d42838ff50852034c02c81f9018e3dfc0448231000a1c2c0f08bfa846300041188be5181632440808c4303ba10544f442318a0613d424b8001046209440f0882917c22f4420a8a7e8463301c5fb8b2507aa20320f0c1dd04a2280a044c00118ee314c5ec8bff18f22cd40ee825102160222069c33f066a096c000832d0482078406982310516314c1ec8afc85170f741ea8af8846308c4145822d027a20cc603428b8a0613d424b8001179620a41288a748463140c27a849713ce294c09e882881a7000419f832d04822f944f58b0918ee317c08083e313cd01ae00f8001067e0cb419a86fb0dfa0824069825b048201ac5848c7718be324408083e30d0607d452a406b80020a2c1188bd917fe2bf40358c72851700040028bfb18b608b41288677051508c6000867d04622bb45748b0504a208b4145c1f5148108c60ed800107c604341188c0717c209442da804d1ed22b52118c67d0a0e13d441c85990bc210a48c981e083eb178441c41e1800230cc5fb8c3f15ea2f44621806b845a01aa09ec1dd03e22bb2080c00117ca08b464840d38d1a0e5c3a04067805e3a5475d80090d6206c2029c251148100ae21887010dfe019c0158c8d0b7a0402015c06700a632bc0008bef0b0e16bc0698b9f00563aec40b8c6b0d0a173a069c06701a631f428384f5167e12342cf8ee9085e04f463583e5162a050e02c8ffa827b00045f7858700ce034c63e8053195e141c27a813d178e050c0158b9f167e12342cf8ee9085e3ebc7fd8b15010e008414541438f361f4c25e402b80022fbc01586ff0df606c40a182ab1eaa32aa09ec0d318fa019c0298caf00022fbc1da84bb0ae2410459f8cab173e2e0c761814280cf078458a813d00022fbc6278593005e034c63e8c6b021a07d4646815f178e012c0338bb90ed208b474a8c9d0742103c2de87010df616542f28aa10c7619c460a8ca7044e222a0fac1e1162a31ac09e800117de313c2c9802f038a30520f0c13d189e0164635800117de073c7fd8b4a827b313c09e8c8d07ae31aa09ecc4f027a2c541ec8c6a827b16f462781f500022fbc19684f50676140c02c820920863df45cf82db1956127c09e40d380a632bc27e83350676140c26581e1189e034c5e384c9094e305418082eb153e0f6c1ee8c8d08722c52069c1e1189e034c1ea8c6a81a7014c65781e101a632342de87010dfe15f462784cb09ea140c2cb8cab0423125c091c4751569034e0008bef189e164c01781f50dfe1bec2d783db01a612447828cab173e205c16781231d2a1414004803908e2467411841e183c216f4646836500a607842de821100022fbc6468587182a32bc86d8433102e205458a8ebb0fa60b92108ccaf182a132c27e83350676140c5e384c90602129c1758aa283c3014c657800117de078464685870422436c40a87d308ee2f1c25ecf8b182911de0298caf03c232340008bef0b0e084486d88150fa6205c75d82e5162a3054219c00117de32bc646858721b6205c75d802103620aac40e8f8308662fa45cf42e580be00045f78037182a01fc59d8b4716fa04445a542118d3a078638086ff020316642be4053930e014c6468c15091e31f42e1800117de07840ee810083c31c0437f80590afa2c542cc83dd189d04062478c7d02022c541f18c6a820307d40298c8d091e31f42e1800117de0cb427a833b0a0608247fa8f7d2086313c24b8cab173e0b6c23b810080a7123c63e8365098a2f1c60a805300022fbc0f085871e920b7c54741f5897a)) (q (ReplayFast.packedGroup 6 0x13142e182f70dd9007e59c8fad1901007637f86fb0b461352004c7a907ca0f9c629400780d600ac38086fb001200b400e8037009a17fc2cf8fad1c8a364431a840f0ce21a240298001067e141c19684fd066a13d419d850304b6001c59c8b21164a2cc45a0825107c228647c8848d05b62d1458d82bb14c9001e19f833504b600040338007000a2f741f0822e800f00bc013822b003e315c601810b04a2222c14780070efa1ed200fc3030df6007c5a3879f0f6e1e6c3e985ad0456094452281d3051a0d9c0144067800232145f28c0b03e6161c5a385b1110d014e00e805900d600240268fad00561c0401686fb0b3e18d4344801d006e014c19f833504b619c403f811501b203f451e822b00560e5c53786fd14fa1bec53d830300ce27341bb851f0c2903f612980bf16ad03660008bdd17960b2c5a94067872e066c7a040538002321462f8be51682302c5a38ec302b90136004801d009a014c01b802d00fe045c044891a80a7016400e402f83e600ba026c01d00b200ac0358009003a00dc041804d005a0cfc19a81db00ce315c6408c03045a1a0c06c843d0d26321412d805281b3315c64086830b1a08b46018b6b049e0144083828f0f6a1ecc75d90011fd606ba033c067003f2fec1f0801f17fd019e0268037005a0cfc19a833b00ce09644618dbf01fa290c1278b6307c22d9c24784bb0602036452640fd815608b41f0801f18e502fe28384fd09ea140c1278b7080cf0cfc19a843d0d26096c7e180670d0a0a4a033c50709ea10bc0448a59148209446488c5f08322d02026c037005a00040028d7317ba2f842c08059009a0f845ec848f01062fac0ed85af1796173c40a87d316ca3e2c5a98ba3087a019c6be8693062a0752026c00117ba2f842c080051ae60cfc19a8bcb19622d4c21e804d0d26040412d825114ed013602a800117c2001428384f503d610bc590841914a10076004806b0056000400e804d01a202fc5ee822d190103460008ae9045a2c1205fc02b00d6002400e804d015600041f280bf17c2161c01082e8817f02ac08683e503fe1a1405586fb0baa20643f184550c1e2ae2055c82518b5013600080ab017e001457c81f30042013476e40bf81560004016801d017e2ba40f9868501a210f4349820f13dd03460558001005a02fc57481f315be000419f8335041e096456c8aec817f00041f281ff041e279a055c0ab003a00045ee8c5719022c04341858d021a07c401081af0f3e1edc3f18295051e0e3405f840f08ae153c7a040bf807a00b40688b6b022602fa068c24f180502ae00e802d0a0e13d421780890156315c6408b0116721a0c20c810d14b22244865869281570074044802d000202ac06880fd15b5034634283e5021a034207ec685011213d4283842f0002042c06883e5207e2c12044c00101fa02245f040fd845a08ac59e40d181fa432c44740ab8002001457c8b3103e62d1c026c79b0fa62fec0268a82803b00b400087010df6167c7d686350ce21a2410780ab003a001457c8b3118be2fec0848251145d007619f833504b603440f3801c81a300045768bcb18162db4592401d800216c4068811115d22f9459083e504a200740e141118b0e08ac1458ada81a3279c4ef83e504a22c22055c00117ba315c5808b39190a300c410810d04563c72016c001067e0cb411f8fad0ea900260358001005a2f7462b8c3b0012089c0558b0107b204340f88bb9009a300a055c33f065a00040a1823e801301ac0168c3b18ae00ac0f0800881031a248c54067867e0cd4467400980d600b4004800117ba00be0ee8c02801301ac0168c3b00022f742c9802f001200ac38086ff09ea1bec281801f18de019c31d840f16aa1f843ad81b105561b241088c8680cf01ac63784f50a06167484d8123190d00b6004802b00021c0437d802d000a30cc2c981f30102317c2d6867b015603443a687d5102e103c31d859d00ce318a068c001000a07cc0408c5f0cf616b461983df15f201640688b47166200c403f81111185034600080050b26221a055c67b000200140f98c33005e0cfc1968227047e3b743cf8ebb0f6e205c3a683df15f200c402c807f17f603ec128828e810330cc00080050df61bf434480d115f20f7c04082270c72462c207824b16aa1f5c3e981c481030f7c3448001000a00bc37d86fd01563b74207879b01021f4c12581c58ac62fea068c23100020cfc283832d09ea1bec068402d801200ac000833f0a0e0cb427a86fb005a07140e786890462034621580d08463016419f8335046209640f5c0311f85073e1eb8001039e2f940f982e50062045c03f8c0b00aa19245b941cf8002073c0f581e7179508be00f8bd883d716b41eb85850d0a00040f5801f10523ae441d8bca83d7000437f86fb0b3a1b1c3648471059e36cc5c041cf8b5a0f5c34287010df607cc0e787d503d6103c40b8ebb03ee089c31d859d045e3db4461422f8b0a08ba0e2c02b001200b41eb85850d0a0004380833f0a0e0cb427a86fb038a10ac11f863b0c721674344823303fe0b942d6874d171e205c590822f845e2d12172c00117ca073c5a0423384662c220e2c02b00d600240e2802c8467000457481f30b0a1c0437d85ad0e9a1f5440b840f1d7607dc113863b0b3a019c586422f8df6019a0e2c3d70d0a000428384fd041e07145e58aed03e6) (ReplayFast.packedGroup 6 0x94c1288d4683c3137c81441d19b26079c6dd406b8f1a394403541cf8a42130a0e1c61303861c9c27784fb1d2e0ca42fe41c3864a0cc474b84f30bf902264f1889d19720424684402f86f60d6410d8089005e0ce424e81c305a500be0e7808906f60d641cc81d1005e08f47b1402f86f607440e7802f1cc2086c74f8791058600ec12481df028b051477941d186f600bc730821b03a21e440df88d283bf3cec12c41d1839e0dec10d8359005e074405880b9028a46ca0e8c089039e08f416c859d03a20dec0178e610c6617d478a41d392ce26fc7848acc83a30dec10d835919062e94329825a839f0d6410d823f06f63f442d08c83038b43dc4494089843600bc1ac837b0112395c24e834281130dec10d80890f220d6401782c10686070e1d2814580ba0962044c37b04360224317890881130dec01785ff0036234c730402f86b20cec000837b067e00bc16a87550b3a1bfc055825a805f07141ac833b00020b4c09882d50d5e1c0419f85070dfe1bec37e837b073205140ce873d220a070c3638495218600bc04480f114c6225c4e58a5d22da1e2c33241c38e020cec1ac800105aa1bec1bd8399028a1cf488282d302621abc28384f50b461b1421481c30112073a0a2c35906760004169833f06f600bc1ac86fb0dfa0dec1cc873f06b20cec00082d305aa1bfc37d81450066050436391e30b3a08d410a81d2828b0d6419d800105a60b5437f86fb028a04fc36391e30b3a0224106878513e105161bd81c5067e05140d181d103ab03ac12f414586b20cec00082d305aa1b140a241d3811227c20e8c6ff0ca500be0178258838b0dec1ac8399033e07120e7c0f11251071628384fd0df61bf482e873e8387475435989f28363004c00680bc835f1474050861482f3030c392415d88d6058c264414b8dc61b742be41238a2a2b8a08dc53514350446295888d0df605ec2a58bdf08ca100c21f81110156120c38a4111880610fc05590c28203150439a837f0e4903f61a585c913ed03663c68e512056399c38240d78a82149439280c30e4d034e33386610af9034611b823b0685033e59b84930859030e2df8ef11d2d02fe2dc8d96815717d40bc400ba056002c3f340678a76019a046c78b108e01ae3f38bfd013617fc5ac406786ee393c4298c650e36031c31f8b60809b37ec71d82e71bc100fe2a484090cc210fa015c03d03be0efc2d18714803f08146cf401d86b219ca004c03700b20fb41e88f19073e0eea003c33b0dfa0cd40038009003a131417b814a803b00740268007003e1714000820d0056345c2d8803f000210f403383e5183a001462f8c670b0e19ec407406780021714106833b066a0be406b8af080572fec1f28d1715d900760268009003e1714003802b00020cfc37f8335041a096400e8067011a2d5c129806b1815023637f80bf00d712e454b4067800e007c01f8a02803b0cfc19a825900021714106803f00ce00740358a03049e2d7c1eb8b6280d70cfc19a825900021714106803f09961bec37e8b570abe280c51b8a3914660dd4035406786760cd417c833f04b200042e2820d007e0cb416a8a03141a284c0338bf317960adc607406780020cec19682d5049e019c5ad406b84a6144c21d406780020b9c5f58ca916f60adc12789f4809b007c2e2800700020834003804d003d014e28985330eb900be01c808c805b00dc1dc4009803e00b4004802e809b00fc482402f800e007c01f85c500023ec4016c0070002007c2e2820d007e00b402b8083006e0744482402d800e007c19a833b05ee00042e2820d007e13f437e8503151e13240168a39142628c436c8c7b07c2319a016c6fd144e0cd419d82f7141e13f428184c9019e287a013c027005a291c3028a48805b183c3038a92804f2a5452586091531007e00f800700560004380833f0a0e1bfc19684f50df6009c0179139009a081c346824120c2014c033806b005a3efc21480ab000a307415b8c62815702ac51183d918320adc62340ab80022f445f083d9082a2872035c001067e0cb41208a0913c202ac1ec806b045a3fd45e8406b9fea30fa033c05300022bc457480d1104e2c32029c00100a62bc40f78ae880a700040f881fb1799013637d86ff0056001c017913900020cfc283832d09ea1bf428188390b32165424b8241009a17843a0873f033e10a404380c1005a022448a404d8df61bfc0179139107216642ca85ed0d16034a017c32d0676478c41c402d800200b45e68be705722e02016cb9b056e0aec5c34027803e00ac0038027066a0cec836833f0a0e13f419a86fb0dfa00b439f868b04b6226421f402d8e021bfc37d86fd005a3d9c0cd819d010a07d43a0402d80ae020c03f819f20c21d02013c02b000e050c28384f50a06009c2af82070236139c345868d085e0fe424f85bd00b2407c08a81f8804f001c19a833b004e0bdc06140278a0613f42648438803f001c000820d003e00045ee8c2300b200b401382b520862e42016c05900020cb419d904305a5009e0008bdd184607bc37f83350dfa0cec0138c0318460cd419d8c8905f2281a00fc00117ba308c0f7832d06762c0410a802f05aa321c15b8a09150a00045ee802d13c208b4115801e805f000410a8b0117ba308c0f78c57009a300c0178885191101361f183d918de007461d402f8dfe0cd437e833b004f))) (q (q (ReplayFast.packedGroup 6 0x291e49b84d11265078e0f18cce948b333c0f38cec948709142d0823e8a07140c8bf83428ddb0f043764a4188d245fc51ecee70af928e61f383db19c11f2e1ab87ca946f111446247cb90ae1f2c42c4a3385ae44a477d4a3189e22fb2516c3cb0861288e05c89f891ab1b1446a405f80be3e62500c28904e60a0c50049d186da0d9c4e84a218cce034c4f18c5c943f0ecc05c842c943b2a748a28aca94332a6c8a28ac89427166c2f245078436141a507c5e10d2528363ff88090ec6210a455c8ab119928262348430898702e48b184c2940f393c4298a0398ca3cbc83448dd886a0fea453d145114d22ae455916911b927e66f288d293eb05f487448d391a602c400c4229845221ba0dfcffd0afa06fc5e449f399b207946e549f1866e02424f7c54f1f2501f6228807c93db17c44b2416d82da059400c49eb84ee25d2432c30510c927a631f843a93cf0a7418049e38c5e18742be48d391a600624f0c4af05c1080610081e893bf041c07f8d2493b70b1c11f49cd92d20c144aa49cb8a2e268a4e0c44d088e2aca484c289137123ce1cf8daf000d23561d889ec91a73cd476848cf84e60a2449e48c391863792463c27713f1230e23582e08d5b11a435648bf868e45f245dc6271ce92276463844511a91ac6358899e8b1b16346cd4899862e435a44bc5331355224e51a8dff05b1088e1118ef49123347c07f8d4e8eb343346a0456f8eb215ba446c01507a1222e20186a32025221e23b857c910b04ac86f48818c5a186c2be4843869a397c858456ba16e3a4c2b5483b869e061a41ac5ff1e0d1aae355846e8fd30db43f4474d8dfa1534279874c90671ccc839467f871219fa415c5130aa63a4440247658f1a3162100c2012231046e29a87650235007618b81b3003920a632f8892904f248413f89a48d6b162435a88350f8d209637f8ed6904706cc3c847bd9b7e005423746118c22208c3de481d8cbe2d741f78696902f11f45ef481596b2391475a400f96b2003c75a480f800e0b82085c10b1a15003e0078e44901b0e143fac7311da91fa61b48a888fc31ffc3c68e510fce3c3c5fe47d789961f5a30fc3a709ca187a3ebc5fd21c51f561a88d0c821f094c08747d39cf61ffa3dbc6c306c21fd46f281108f6b0c7c17e45ab8a26014c2d5843a8b47189c2a586fb02f6092429591550806393435185a31db202e421883c307791eae30b87a98cee43423d3c5fd01f11dce3c68e510ee51e7e39a81768ee70d5c28f902b030e2f8c08e80250ee51d2e28f878b108e1d2c5fe479b8cea2c8a1bbc51d06ee0aec5758cc48b5316a40b5477d8f161ff442387e7201a154a26dc4db0bf91db6373883e8397132c0e5476986ba46a23aec5df0d311c362948ef50e191d6e04d90dc8eab118c8cb4751a25241923a7c3850dbe1ca20e1c64f03851d361d883b301a61c7c80447278a6e3caa392c547212e065a0e5d0851755037e06f81ca8e3f2f7c2338de4873b14a41ce471b8a9a0d52385c54906a91c0602c871f1e311bc602c8dbe8ddb0f3403f45218a7a1482368c06701191b3e00383be8d97001c1fd46c9894e2c0a118c51f046112ae36984aa8d8f00dc03440d78712035a352c78d1b8517f61d385fd0d5e34dc54585ff061e3be2118c36d069a03f411882368d3b0e9c61e8ef50c56304c0554691869a42c2339c60517f919861ac8f308acb06dc2f0821483a315940e841e99bfa340c0f48de28ca71b4448642c19c9e214c16046498ba218ee74982928ad7146c2b54635870241d230bc357012517f629380f10ef204c4427902f1e0117c64a8830512ed175602e8bd28ba314442b5435586fe0d7429583548b9307940f88d988b8b0e2474045b581ca09722d8c451211116be35287108b5717fc77245a981ce06a22c9c52b22b916360f88cd48b17079466545878de220f22c2c33309fe1c9a1efd07b0e9e38941ef8cf48b031814014457f871a46ea2b3c65b1e71158e2288c608a43118c26c84c88a0f0e1c1744505836e196227ec04f01161d420a3c709028d13e6151907089eb15c41dd418189f613e477c8181220d13ce2328bde89df165c2ca870c89ab00440068174898b0db429991768987090c7db842c897b41945734497870230aa19ac631066a0922068c00101a112560bd901083c314840f041c38e56070a249c687234505762a3815c89230d6c89b448f86f2276a01cc0390d95120e295888c88ef1874606447580022f2a22ac00115d110ce0008bee88632ef43b64429870a460220dc5952319106600088f2882b165430b42c780020b1a1fcc385217d0efe1cf83a582fe05f41e68a2b00320ecc78943a18a8a052c392439d86ba0dfc1aa4365889a114451043558e5e05e44214335a0aa090a17cc72b029908461e0821085ef1a442a840d78e5a035a175c0b71f0d0ba637d918885cf09441298d4485cb0e048d342cb822608fa126c24d21610b065838c648577147430a41f383ba07cc6f142b586c617c20d3c041034d0a561b681ae85270d3c3ba428f869614740c242318d5e08c2146c3131da508ee2a0823a8517150483b424d8f9a08d67278853046908ee3988a0a846f396c1c8423598ca443c83442338a5622fa0e7c4d9039d08c609889c0845f14cc38d4211800e0e7a103c53506aa34320fcc8530f8a093438d41f586aa181c225809283d7) (ReplayFast.packedGroup 6 0xd6c44c42e19fbe127a104c5451125080e7608b170481005e00b887482b707fc0f28de281db07fc0f88dc6802f0bb400b404b8c9e121200bc0ed072634bc00b804b2376056c1be82030411056e00b804b01da056a153c6811c55056e1e082e102f6001c1cf836502b508262a3819701fe058c0b48a2283ef18a48ad40ed878203b4025801703ee080e21e90b283ef153c0258403000e150c00b91bb16323b2c1ad87771132056c2288a6882b7153c2738a4b1c3903b6697804b2376005c2a1837d032e058c0b488d30172042a025c54f034603b400b848902b6012c1f986968097012c20d91bb002e122419080ed0326056c0fb837d06b60c8434b86950bb23ff4641823922e907de1ad837d0732459434b86950b2a17640fb84871ff9056e00b804b010a106c0c98189044e128c4be815a809703b400b91bb06b60df41cc84890096082434b404b802e03b424490eb002e076c20d81930312089c251897d009507de37086e9054d03b600b91bb06b60df41cc841b032603b40fb9161002e12241c981db0412080c03e8e2d1afe34947128ddb000a2d1c2d682510ee107de20d81930312005c11384a300fa056e67a804b03ca376a025d1711afe33d479d8569007600f402580051c0e056c80281f6893317d42dc86870cdd122621e841a890f0a94180415b9ace35fc08e815a890b0dfc1d0445b843e396220dc41b002e108c0d8803114f1108e8b9810d020e32f220dc0170217277c0858a6e87270f0404242b7856e2c9a190c01b097e05662ff8158802f005c176c54f227e068a170c28704de24f20aec6fb02b90a9e1768a3c82bb14a468741038dfa1212079c9bd127e23144da409189423dc416c40398a8a3f3a00bc3c10a8646ec00b8085000e00e439c85ed01221a6c1b284030c62270c124852b1a8202e472a8ed908b61fe202ac90b11fe271448840398122153c00b8039010a015439f8d2f0a9e069c003817b032625f431484c3073e379404384e7091213e483882a70bde0572048d1bb002e02140484055802e021400b91bb0e6617b402a80f306c902461cb81e3121900e600b8085007246ec39c8733002e022404d8055088e113404880f30d163dec55840f3872e3332048c42313f628945138f7b06ea295c299863f1b4d01568dd839703c6005c4864039802e17b486c40178122005c01c80551aba0f0403f81b50062090c3468a64812300e46ae80170782015403f80310796106a01cc54f03460f042a780391632001c1cf8017032646ec6ae84990aca0e4c0488a5905f60f2c5234091802e46ec6ae854f007212645298f3b0a2a1ccc4be80070326159458c839306b603cc83180910da6084c34685db0f1204c44de85330aa61ff43ff88530f1a1c64190818481232c642318a4d05c20f2c243852f0861016e231880e8073005c8dd8d5d0a9e040c1ad84990c52458c01c805b0346140c2f18a67175e024404384f88a07139c1ad84990c52016c8b18565091100e624c803914ee139a01cc81f093218a48b186f30aca2c641c9835b0072122607989f9034e28b40ae8087091112661e0810882070f0400380171aba46ec2a78b1909ce27bc24c81a30aca0d6c02d85030e72040a281c1b5106229f42ed8a0880b7016c0c988cb20b112668dd89ef0e72153c2738b19000e005c1c98d5d06b6207c5298039020714b44614073946a39aa01cc565233e069c01c8a410a06176c5338efe8073150c26483cd0d52428a00bd1bb0a9e00e4376810300e601e4469801714a1040e37681030a9e001c459406988c6126403446ed8a9e46ec6ae8039111223cc03c86ec91e70e4c03481b50062068c121868d1491126601b80330931222601c91bb1aba29ec1c9805907960f045098888807346ec2a781030072295425f88f294fb150c2648a5987961b842184039878246ec2a78a591aba27bc52985650776040c2a7803894eb1f9c4a040398112069c01c81fb1fbd00e601c846309761262529c1b5041527be6ae81089127084c56789f2823706cc449410393de46ec2a78103023618a48b18a530c52090c21683c10f050ae615c8dee8237046c8dd81030e721ccc6ae8a7514f700c43764a79878201fa53ac09b14ea29de2f1821294eb2afc4be89bd0a6626ec2a987ff14af1e343f34a47854a10c208dc3c1237602240818739157e0e4c6ae897d1122291c08d88f714921a3453a49e582ca13e23c4c243048a06cc0db83371e6a2904097441b836a29946d6824282131e244f94103a37635742a7854307820f344f2900914ae3d64081841b1b1a0422444c3cd079629d42a1843f0816142420d85e51112083453280d1054e006253ac3cd020527961e689e51eb21a6c5258890942718cc7ac81028c67106c2fa86330e5e19ba081c103048527961e089e493e7084c509820a93cb1a6c52589e483f7084c105859b1b19024679a809083c727cc0fd81e294df277c6ab42018dfe278c37941e983d2080466f81ed1ba529a64ce89b722d2253a533c055042529960da820c90971e5c727878d1ca21ff44254a638326068a52ec6771c3e19ec71346778cee1a047104a5983460e4c8644a578112295605c8a53816229460d183930e4929360d181932331292e2a78a4704ee2842524c547032e05a41098109841a040e0da807e81ff03fc65e81091a1503fe08180ff196d)) (q (ReplayFast.packedGroup 6 0x7ac6e244bf963a24921b7c36f1b8912864db919512e910c64dc8879050224aa1b7c4311a5e14d425089b916461ffc3c68771004e12844dc84450a220a444b4836f1f76031c28644a189421ff401387ff0f1a0dec8b6821b09732c7449344a18a6a14442a98b23103d120622083c1131511ce1e088c088c30f0448d4431883634ba20ec441088e0f04435441b84a6009a20ac511076f19d42a94395862e44da17dc65f21d50b461c08f308573128488e42b581c20972129c0e9221908161ae913706f6086c30182b50c4e094c89982050d31051674f89830bfe0514620429181d2125a129c627130508261ab85110ef907ae2a2883282bb0c44017405f8b2e1a62013c99500be009c223887480bf017c415802680bf009c0ae84bf0882017c0f1c3c11311017e02f81cd986a26f2090c3c113a5017e0cc88f70a220d040e5402782ba017c0908027014625040b2c51109d5009e090805f004e057423c88a48243017c0138017122503ce3f2841c80bf009c00b887504d2249a013c3c1097e078c25f8511004e017c29a85530ffa30d40b2405f927e03cc27487ff0f1a048425f802702ba017c0f581cd033223ec2a287a5009608241068b1d11c108363118c5c8413044c37341cd80be07ac27487ff1ca207342a287a5009608240cc88f9100a2382104c35b0c46412c18d85e10d3107360cc89dc80bf144402f40f389d21ffc728878d024212fc013867101f60574288838d094608240e68535163a25045fe902b0fce1de437b841301e61eea104c199061a144410488f913ba0d5c1ba843b00a618fc3b34209861a26f438784e88243009c28884bf0e6604844de85330aa61ff40b281e3833223da0b2c9bd1182132c3aa4121897e009c0908165039b06644e74165897e057401381650e6626f20b2c12102ca066447c41658a220dd421d863f10221b4c27487ff1ca220140cc8395072e1de41ab88e10d5e014c2d583cd0bfe05943a685db086214bc35689f1021105964868109022a078a090c93f0e6626f428883731f7617bc21d40f3852211cc34f812108c21eca013c4bf004e144449f80f30a8a1e9421e86e680bf0dcc3708fba804f12fc01385ed041a2432013c4bf0332009c4608463127e132c2a7815d0e7e151428884bf04a61c74264814f00be23dc23d896480bf153c39f85450996230425f893f04a61c7402f84630992059418a837f0412073403a8019022e413a129c73f06fe0e5c104811502130b9c3794027804e17b425f8397121a0b4408481e284a31b140a09102841b0e5c3c28ccd021300d41e68082804f12fc1cb854f02ba1cfc25f84e90ffe39442b28007004e08341298667076a10f41e684350e3a0dfc2a283950212045c03a806509020ae4319878904a10ae617d89e5066e203a128c25104d6249a106c20d087a353c1278dd4856f01d408c425386fe151425c872884a3249440289b683fb18143048928804f12fc01385ed0a9e139c70a83971bde07f4486420d9c3209446ea4027804e12fc2a784e702ba14b439f837f083631441cb8253086a040c23480d3041a06dc31e8087000a386c15b8950841b06cc20a820c84a7151439482530dc604544f94027897e153c273815d0e7e18e41db863d010e18e470b8e1b1aca0e5c15c8026876f139c18b83b706fe0c5c4ff81170411106e0ae84e90ffe39442b241eb8a220dd420d843a82bb12fc418873907820d740ae88c10a523a5c309876882bb12fc41883c1118614440ae8441088e24cc0f580171166223c29984098cea15420f5c98b03321ce4288853306ea154421d87ff0c7e1e3434a862703d6031c8608b1d1391057625f88310782153c39c8e1d18d2139c0ae84090ed30f2c3b448f38a9e2842418c3c1106223ca4becb1d149d23ce461851101e5234e22289b89197423c6c242539c32094c6a748c3897e153c2a2872f073a0f042738c35118220c470e48c1a09a261a45dc275126922ce4e088c0896f01f444e4489896e1222025c733009519de34186768e9b188c50746ff82f61d32330c3790cc113ce37f84f291330dac4e8489386c622ea380c017134d0fb61f687008d8f0fb4363428d87020a3211bc34b046d07561c381d4897f12fc4ca488989f224d241ec9b5107a26f2418c4450882261225fc4bf08820f044c3482b888a207e220860e901f026400c47f986821f3a0e5c53510ae1e5c3ff8b0320d2448c63285510da618fc0a780c703951e1e2cf86988ee32c7449547658c0a4652387c2c10ff917be31f80c70bdd1bb608e84fc8bdf094c37944bf9b8a1bb42f784be8ddb17bc00b89770dd309cc7d445ef927e1ba42f7854f0dd91bce6aa824f1bb11bb607387430dcd1ba64bb86a91f8d183e1e0898489d720ac402860f09d61e1a373cd570dc3093c6ed46a98cb60f0453945ef8bde24fa25fc4bf10c517be2f7801712ee12fc7d4469b84ce24922f7c0e70bde25dc28a89bd05ce43422f7c93f0bde25da337c267124d17be8a98fc68b5b09ac48c456984e2240a2b2c9410ce624f2281c275137113e613a89928987093c6f044bf8986005c25f44c3802e46b225fc91904d224c2244cf4d0155121e28490c2890b1b9c17e41598036056424e441b84a2376a1c9ce510725024680a809088331064166870e85a30b4400243939c261d921b2c511146d0c86320859085db) (q (ReplayFast.packedGroup 6 0x2840548860832301cc0cf80a703220674476419190da264c0c8873503f906464368993032207f64cc914918fe24d20c8c86d132605dc13b8934814f26d4039819f228221d2039c9b700e624a40cf836e80e7029c0c889bf136e067c039899710ee31fc4a0837b043645b43c58397005e0a4c4a940a7833e21dc4cb80a7136e07f431c84491c55029e0cf8877136e029c4cb89b7033e21dc0c889bf033a23e428e80a1043612441bd916d0f1620ec4a98317050e243a0c8c9b7033e21dc3cf80a784ee2502039c19d11f100a60148073136e25e4053827f1251029e4db8979014e09d44a040a792f23dcc2504073805225dc03989ad04ea29ac49d4073932a00a44bb80a700e60644118819b08f22382118cf73136a09d41184191814e064419184130d3624f2209c27f04ea244a0c8c191136a06be13a893e832326d41b5834d17c6211c4288e4f0ec60e441818497018e062c0c8814f0a7212144d3407392ee029c4da851b069a2f8c42788510aae1d8c13a8073035e08c60cd88e2835f066c473914304fe0c1c7a988e111be0d7c0d98f81106d01ce428876304ea213c2ab834d04fe0a143488303035e24bc48988ff117e29d44968185013606cc0988072835f249c10d834d10a21d8c348884f0aae061c04d89ed1cd62432053c9b5051221d2014c029014e25ec4cc89b9137e11e48a0892b10f209d41488942814f00a44da80a712f226c4144887704fe24a40d7819b11f106be13a8da91281029e05381af08b225b20d7c28904fe218413a88631b52125c07b885c814f029c4b9896d0ce611e44238919035e066c47441af90a63ac48358930814f029c4c8827f123a06bc0cd88ec835f09d46d48934814f0d341b6860517c609fc423884f10a209d42ab876307220c0c118851b0f72061405381ae846308c40cd80e5092e248a118c19b127506be72780fb035e452c14888e0835f238c89186ed18c905461b6885b20d2210c3cb8bf8805305440148991132625b40cd828910d900a60a88029136625ec4dc8289033621e2014c231035e159422c860506da0a2413f886710c209d414287b90052218c42f809b1d1221920d7c97510e626dc4b1836d04e609f405081af127a24943dc8ac5060a086c2ff8823129d08c60a88231033626c2118c23102a2104c0cd89608827160433988510ec6104c30287b9013611e44fb82750336248c5528e891275104e2098581833625ca209c8bf03362532118c151033626b20a8c99508260544118897b121221e2118c231136e15964bc84a1851221da118c23112c645044334231846217bc22cd14110d108c64ba887301420dda0a8c41301f608c40a885810e821782118c4130942074c28d845912c625a44ab860504621d9222cc459135626e45f887950ce512862098581094226a478489668943146c22c895f12c6255c30287650f72211c16280a71c9e448c632815309f9116678489710bde2692209c8f511d223ec47c860506da11e43dc802911c209d4142809b1ea6238c74488de82a305444b1896912ae259c3028673046311e43dc82c5122e0a1404d892f1d1224020a8c151136e26fc4bc837704ea026c05489411252086c7358285121d05460a8897b13721594302892b0f7209d4142809b12863a24488415181f614ec11886050ce60d5c3dc88471cee029c727912318ca054427e42318a76146c37b8975135a0d3423c83771db61c14492809b094217fc2098f8d158a27dc07e82310f9a11644ce45e18bc2259c4b0894522d2073c4ae45e18bc225e44d889530a3a0c140e780fd027626822f0c6030bc2073c2f7896f22d2251a301c9ad12e617be28d834d1db61d922f0c975129e29a418282308b0325ec4dc89bf113227342c042f585ea330a2dac513232916ae35c86bf0851132689086c30bf20b540688eae85c714a4361912e81e714cc3c5878d0f26214c3ff885120d2451c2a940c58df20dd440887c90daa1b5c079405f818a1954327887b0c4e180c171870d0d42017c36644818cbe43f2230c3132155107632e85b488370e2c12c411b8626046a20ac38b0436039412c43b786be30021b3c72f0ba50c8e074826083e307c46de42e38e56180c0e1887b018a16fc847425f8436390a0f5c62d0e12186c8c18e79085105961af821b10361252079c7530f8d028e13f891c804f265412f841d03d6009c2d582e304be059419180a30a220d9c4dc8609211203cc58e436785c6097c0b283230a664222191c873099221e2171c25f05c5059601381eb04be0b8c19180a302ca03dc00b854f018206a4085873919761052191c51110f214cc1db42e3802e249a12fc25f08821114307802703d603940b5838704be110418581990a221aa483c83c108c2120410b896b12b20d2458e80a90df20db43c5861510a61f141718d18861703941c38c2a84bf07ac013838701ca43240cc816b083630ac12f84c70615097e28885e104be19d42a9853304fe26e212fc91712560d2c1b387d90df214cc51d863f0aa6097c3ff8809042e1d8c19182e313ed17864bd8919099225d22d5c66d01ee43b22b2c47904fe2b4a079c0f30f1d14b603d811889d7111c84441eb83d623da264c5330f3507ae0f58d2e86df0a0443b41eb83d620ac1b785110a6a13aa1b7c4c906dd13ae2a984e98ffe1e3425c44c99ee6009a0f5c36f004e) (ReplayFast.packedGroup 6 0xa2e2018f7b0a1611a487b4263a36614ac3618141076632d212ac0e502d6152c5738403087e059c0b08a2b1b7e17ec75083ab097909361d9842a8207100c0814247a192100c76242318a9605ec20180e71a0e221428542058dfe3a82081c9f51ef612241e68204807f151429586fb080640244fa803f079a28ac2178ae101a6052c23483c90205082e2a480e9222908165158f9a84071c4474b859d07f1077e31590e683ab407418041cd81c600620e2c5290e2a16ac0d9c21f1f0906be10d838906c6125c08980e10f82290c4128c210b89064610e904e828f1b644b240958c8224fa014c0290d3625d2014c2750b59007601489af012a051c414801d132905c62ea843e803b067c0e6801d033a23da00ecd6b0e7a14ec00e893f10ea42dc7eb8a1a803b21dc4a08a1b0f2e1e34149866512a604c4137801d121d05661378910828f26544938095135e00a40a38159033a23dc58e878b1c9e3194063910c828f02544d78029028e05660cf8927127e09a443a4095935e00a40ac809512ee3aac47b82531ad626ec0a3817110ea0a0c4864171869a36a40b889ed049905c610d88231cd617fc1874147851626f204ac995012a25da06cc35701b1025604a8147127d05461838964812b26bc014809502b1046e8948126812b025449f826d121902560b8809506da1be46b589bb0a360d3449f82c502361c1438387e7051e17fc04d8f8d12a2054442d82b30f9a41a43e28e4f04aa31920b8c095137a06bc1b581710cb6064434a8117047a082c18182ba835f05c404d81918cb61fd4875832506620e14735820313da0c6411841718e6226f20acc029014e094c88881a082370b043c540a792ee249c133893e81231ce4102405f9e56215c181839280571cac02f4029935e00a401589b50122067c05380bd817a21d206bc27711c502f613b893e814f000c599859d0e760d7429286fb033e0dec10d81590b5e0712048c091124a029c49e8269033e21ca053c713012226e44c98b330006167431b85f906f612fc3c58e4f033a23d40538c64812302f4048891d04d624d2048c0bd0e261cec59980030b3a18dc2fa819f018202444a180c384d624aa048c0a91a5a19040488862817b067c05e886d0502247205ec73b033e030405480bd0122218205ec6fb0a4a0d7439d8b330006167431b85f7033e17fc29f837b0af60a0413d801b0732217c7ea850b025a0aa2053c0c704b100ae0158073936a01cc4bb409188923492039c27f124d00ae0158073012225d4485826d127902560cd88f6812301cc01580a680e726d40158073117625b2039c02b0052035c06181af12f601cc28e809111d2066c0c8409192620d8c63f906b10d2215c42c807b0f1a1e6463280c7078204644b8809b1e12060c41d89570262046c4a3402b936a00ac4ca407981d243dc12e402b8052035c06180730a4a156c2af82a500560cbc0d0821b070e0d8c04a821b0cb239d401d81de8057086c0d0817b06c601e4048802b0c5a025607b838707b6098a015c3630e2a02540159045048d025637d83af22423b6479b80950485024610d8323075e06cc1c3817b06c63adc0b8821b06460d8c37d87151cea3bd476c840d017901e60d0838702f6086c1b186fb07fa016403c849110aa3dc41238709012225dc4de88750ca60a5203cc38704360d8c0d980791d6e0ddc0b8c3db110205c40ea43db870e05ec0558ae7078205c441290de86ef086c0ef8e74854b030c01480d700e6066c152432f86c618b42cb871486470d8c7de802b14850a964de88f71b52259478483c1134d088e4bb814784e621d2039c14700e506c67018e1507ba33b2084c109127d051e0a3855f036106ce1b183228363086c292855b03420e1c75b838702b20d8c10d82030df606cc0d883d10c9a2b9c21a8ec48367086c174845906c61bec73a8a430c3622042f28d3f054a27b418c8de71bde37c41ed8416828f157c0cd8525044614fc074866b01d2125c1b181470136045c1bb81b30bda1794191c62d0a0906ce22181b3063a3334191890283670d8c107823d036e06cc38a8a5d13da0c64366843518361a8a0a3c0e906c6086c37d8e75047e127452181190c36051c4408035090a096419784a1092238a404190c505ad12860748119006a17ec24e806f003214bc21a8c4489230c7c168831c890b045412e422386c6086c101852501d219ac1b1848504461c521bbc96b131623ac1bb8958890b1c24609888088b3110c224886a882f25ac144886a882725bc09d89468187030c01441fd8ca625da061c0c3032244fc0d040c383fa030c03940a7814e23fc142893081870d8c2928e970bfe006c388859d0df6086c1c08e63092e16bc17480db01c2044c36682a3039e08fc00c8b6904b606d406187b483fb01cc1b185251d2e1c442ce821b03fa104c58b81e11f79104e18c89ed06c6149474b8ded01f6089c1188113022e08f420b41fd86c6149474b861b0e22423c0fe821b0826045c776836e882f37cc6a68cdf1b42110c0248c24882739ac1b7c97706470a1448642319bda346c20b8df283fb086c18e82cd1cd6044c08b8cf704b9035e06b80288323064449888cf10c5064613a827710d1035e1b180d700e701cc49f40a784ea15a2039c27512ed00a64d7802900e606440538993123a181c0cf87a110d9029e05380288153))))) (q (q (q (ReplayFast.packedGroup 6 0x14548604355804e0dcc197835508e6009c2a1832f0a2a14d42a790c10aa230c406387ff029e3dec1e08e5109ce0e1449381d713690d56013832f08e6009c2a18355065e14541b9854f218230c4063814f1ef60f04273837d070b02dc5538a2086fb26dc135892886ef03cc0c2436b802e34ba19ac4c321810cc600b88f6865f1bf41df432586ae212a121c09b1b5d08361af87011ab602dc106824285f318fc85942c386c20be2081c51506e614d461890c10aa2013c06587ff1ca2040a14bc3a50421040e3f58772807f150c37d852b007e040a13bc67d0d061f0a134c2f90585088e03b8118837f005c6e2414d84fe244a00bc017127d031628a88c8802f005c4a840418ffe2c3a00bc041018a005a030c0610ffd043e37e817b073e06fa030c5270f1a394481587e70ef22ff4098809b0d5e17fc21785010445005e43a814d021e005c030407d8a62471428a85510ffe2bcc4dd40178b0e005c134829700fa09dc3978322852f161c2a6835504ef09dc4db42698b0e1c04298851304d201f42a987ff0f1a42dc4ca42698b0e1c04298854d0dfa05ec1348bdf0dfe26d428984510c2e154c2ff87ff0d4a3c1a134c5130e0214c400b91c50aa21ffc3c68e510fce40ac3bc8bfd013604c435785ff11b209bc486414d80c2161c134814d10e509a60878061052e1cbc2c3826912520a044db42ed837637e215fc7e717fa026c41a429780c221d438b8277107909a64da8227979e249a111c5270c3e127a0d3c4cb21e2438a0acc5271d96118c36283b1080a0afc24f414d84d6218208fc4bf1325043e03080410b0e27ac434406180c20104062c19912ed02860bd854b043e06b2030c041018a047c0ac88750a66009c0308701131e13ac4904061829a0dd401385150a9e088c4ca8447014217445d088030f02043c03081a70ff64712111c14d06ea14cc28a854f087620442a886d910061e044ca84470142043c03081a70446174c4b2415990ea26ec2b58994829b14544da88c9113a231208fc0270a2a153c43c899912f626ac22385312112154c49587ff0f1a42dc4df82270e720bb40ac40c5823e0534062822790f209dc4dc40c58a2a0dd406291c501f310ec32089b4818b031407c86c30492249a07cc47106ea14cc28a89a701f210ec40885510c86191432086d50ffe3944568835700a61ad438240c586ea14cc28a80c5238a089a062c3750a66145406282270a9605ec37d8bdf08ce132c3db40c586ea14cc28a89a701f210ec062908b0c82235a07cc9a70996133c13480f90bfa21da134c515119226dc2fe8984829b05ec10880170862005c49383750a661454113814d11a1089e845843b0c8221ca0a6c51511920f04479411f829a0104198811f044e26f2119c403043e30f480485d50d2505362a5817b0b460532113c3750ce2103c28a89a713760d5c1138a3f0876204402987ff0c86191436a8324844f132c26684cf044e4714314854b02f6087c2fe8a1f06d64022113c32f123d047e2a5817b044e05344d38531023e26fc1198335099a268a119c3530a2a149c10c8a3f0ffe1e347288d5f0eb61c1a10cc4cb099e17f44c5411f82f6152c113814d134e09a411991c5018b0dd437c821906a6145451f843b1022014c3fe87ff1012190c36c860d0f8a1e34062811f030908ce4d3853114da08ca134c3750df205ec2a58227029a269c298821906a6100c28a82690fae28fc845881100a61ff436986d90bfe1f1445c88b1187a0a5c1be831120da2ed21b5c0070e3d09a6134887686630cc44de4335a11621e2198c17b0422005c493853308e6422c43a43259ca21c142c486108467422c43b41c38e5621ec29582330386189435086cd09de1a62020c04112a10bae21f84a51d390b0e1b083248083010449f42319d9204fc09584d2843f195c20184f3177a42741d890c2843b2c74490420584ea2692020c0410b0e3f1a0dfc38b0dfa149c1028230825f112c4c440b382c23b22020c57f00823f1c33789bd16ea1454313836106d202cc01389a7238a204436c803512c902ce31380b316ea0d8405b852b04920bac6ad8f61041a3e3472383350d760b0c166842f0662087c1de81bf0a0204bc2ec91c506d5010602089bc81bf0874768405f81be04648168196808319bc2bf827513760ddc01389b501ce0d2c299835f06d2017c1c6854f0082046421c87430d2d010604d81170f7201043b343778afe19bc4dd8369069614cc1af80e70a96402402fc63f00be08ba1b5c9e91e410cbe2fe891a864b1b0c3fd90d30e890c8e2a787fb09c2471470e414d8a560d840a6915521a6010444580311ead0c3e466884d115d0c1e2ff8ece85d30ec46a0416f82de0b861708a3903610b861ea83e107c633920b7c16f19d50a9669d82e080ef01dc0388018825f05ec174812f043a425a097c12f01be065a059c0b3187109161b1831707320cc473581171dd9090e198821f074103461b186c322420b542ff801b01a105e627b84ff02f2161201ac38301ce0a940b381611de6090c1228119006a3cd2180c0b71385070e312872b03860be438683250caa1c8c2dd868e858b036c84942c18a860aee4fa8a2a8553150c50142a581ce341a145c0e90a860a2a14ac311053a478c2f385bb091d0a3e1c3817b0a962b9c2018ec5046108161c580e71a0e08140b381611455) (ReplayFast.packedGroup 6 0x2652025c033032a035405d81050556002c025829d02ce058402f8ef302c9017e05d80510066041406a819500960a7402f82ab00160e1c31c866b01160b2412e8259044241940a081550f7e0b6c0e0807882ab1b1435e90f6811705ec1c3829d1faa022c1a1822120ca04a6894825121a9022e2198c2f193a07bc11688fc80bf02ec082801309460aac005854f09c247141c68c7d0ffe12543c6836f023d012e00984a30556002c1c3831d203a012c61580130946312426a82ab00160e1c8ea829f00bd012e1c3901d02f6153c27091c5011631f473040338556002c1c3803306520962019c0d500a202ec082801309460aac00580330a4e054c19f902280670c2c1c3817b0a9e13848e2808b18fa0a740b3816105a228ac110811920ca447c067803300960b6a06ac0bb2375014605d81050026128c155800b070e0624125854f0df60d843fd84e1238a06a46ac80fb15ce03543bf87ad00a2407424a808a80a32b9c6ac83610df60e1c0bd824b05be0a740b382d102c219ac7ea8221003244ac1648e3b1bc201442e6408b863a022a07fc6fb02a902ee155800b01ee0aac005838718560414155800b0332174c0098ae70946228c62484d5017603fc43a4105820a058c2a7816b0026128c155800b02d21d1c3a286b706c20e1c0bd8749037e12547ea8343035605e418981b902520b6c0ba902d13aa34c41079025224106e618981ab037618dc12e8de91f4e19a461084f1119505e61b084c9146505a6155800b01ee058c155800b020a066425b8013094609842a78317033200bc1ac838715ce05e480e81690182153c27091c503710416155800b01ee0aac0058261020906fe19b841a820b153c3a283970a9e1cfc3a282ab001600bc08282e3066e408a082c2ab0016066408241b99122347c054886c83571b0435d8c2104b9058e155800b0a9e058c88b8744831f06e48938a3482c70aac0058ae7032606640b1416b8dfa1bec39f41638556002c5738163062e0aac00583590026128c1c3854f02f240740b5911702d30bb41c3817b0e7e1bbc37d86c306860b5c3df813f04ae363c0ba816903f634c20bcc31706b20a743bd889f04ba08846b8875082d7004c25182ab0016058c18b802f06b20e1c26a8c491df602ec80e911705ae1f7c2a78fb50e7d05a62ee821282c70e5c155800b02d200bc1c3854f04b20cdc171816282d30e5c155800b020b2b9c00982ab001600bc25191c50a9e13841ac838701160a7414a8f51225a0ae435981aa8117135480e912c8027269c155800b00263bf401340138026066402689a70556002c07b817b04220aac0058013011605a403e854f08e60f0427380850bda356470e8cfb1c6a04141d641698556002c2a78163a22e1cfa045c2ab001603dc29586fb0a8e0aac005838702f6091a03ec3590729004e009804d804e269a009c2ab00163bf48dd807d0026269a025c2f32209004e2a787470556002c07280fb070e06241258027219205ac0b481631456012c39284bb00260adc18e84c7009a230448683c7075601dc0f48dc1085901366ac8d291c763784026808b00a216dc7b781d880fb0aac00591bb01ca01f40bc898f0a2a25c44d2844504fe248424b89fd082a257c31f87d9135505e637d82ab001646ec0aac52b02a7095414740d1806e10aa03ec6fb0556002c8dd80270a560394013816b051d012e1108ed08027118c751400b837e012c298893f002e05e41bc829d062201f400985d30e7223dc1b980d108e2002c19189bb137a2654325820880171ff43ff8e4f0c961e340c78c05137e05540a9800a81a30e343fe864b1379004e2a780130e7e174a009c311053a0d6425182450d86448416a85a1091e0344009863705e215ec37540d186220a741bc80d0848b128c47b83730a62471412287fd147d0916188829d06f2393c3f6864b031e268c0a7845f095620fa03ec1bf186a05e40df804b0a6224fc00b88f700fa09141b3c9b516462652122c3730a621ff4727824480fb012c0df817906ce145403e83851d520e7a1c2c93f009606fc0bc801711ee0dcc2988245831e053c2d2407d86220a741ac84a300f905e6025801702f223dc4b28f09137905e60df8c3506d606fc025893f002e05e41228515066a25940ab847b136a11144ca43358a6223d447c820d11d90916025893f002e23dc1b9824512ca2fc472787fd06470e4c1cf42458946471428a8c3103a3055c4b2417986fe128c0b983590a9e1cbc1c2817909c247146c08a3f0ffa393c1918bf1066a22f485d8245083240ec0e889008647128c397870b11ea23b42228322873f14c425185510fae26ea1c9c51313750e365878531094647142a8851313410936293840301c60374515824d0031089637e85492091004e37d91210d8617fc30c85c70b4a3d3c0098225003619821c2c72f0ff50d564ad8f0913310cd60ab891704d6258a025c04b134d083622286050c2d0566490826b1349012e198836b004e06fc1aa893f00960a5c23980270a2a150c29a85510ffa281c4de404b804e0d6437e837f0e66151456e904b041a012c310875d0d32166419a848702b10cd61b9854f0a2a2304273833486ab24fc013829708e60e14289802706aa03ec1be80c71ef618fc2c8810313710e160138355052e11cc013837d018e00fc7bd85150c7e16444df437d86e6)) (q (ReplayFast.packedGroup 6 0x1cc6a5824f1ba1079e1b481d31375077e49c8931128604c4497413f90121d8c3ff834f1262250c09f894082b3056449c41d98a0625ea078c34b01e207140ebc78b108e44ec2aa40f1855e0ac407841d3869e1ffc6048808839b196c2a48c8f0e9e06cc34985df085107161ba86f903f1070e351852e82d302b40e64093869a144c29a81690f52024a0e0c3630a52080c0f58363038906fe013897082ef152c0bb41bd804e263a0ddc031223d06e6310875c83530b0c0e141a789960b8208fc527023d06560bd85068323145400e400b8556002a06fc0b101bd02b60568190831f14ac34e41838a2a1eaa0bbc17b0e3d05962239087216d04e63c68e51057e0362025c1d702ee012a09ac78d02c903ce29a87cb064a0d5c28780af171203cc6329123026a04e427e87e682f30d3c287813b028d05de0ae8846828f14d40a3855082eb14d42888408828b14cc0a2416b8be6191c200882c82d3144c13b41558ada2c3a0a2c36d05ed04762238144814b215c3cb87ff02aa1542025c5350a2a154419087fd1c9e448c3ff878d0a2a012c6af80a5023a022e727808a82cb090c6af41638f160576727885302ab1b24891414b813620ea0a2c63b0aa504fe72f83a2826321343b088be8253133c4b8411f82fa119c11240ed8bfe006c2c740cf88064172045d12309fa319201cc47d0b1d00be2458154802700e4155800b0026153c017815d034901be0ab8f0911a611ea017c06f00720aac005816306be086c009837b005e033c0458d5b04be009c07686ef00e60e5c65682c705960962045c03902c60aac0058f730072058c155800b019e0d7c009854f0116009c076833500f21f4c0e940ed804e23c44d491491355033e017837b04361bec0a2408b86be086c1bd802f034602dc24e89da8073033c493808b007203b42eb806e8237256c58e891681ab23c426788ea819f033c26580390a9e03b406a811b21c617f44dd411b81da033c26580390556002c23188d5023626f432e85451dc61b74371814b1b1e3e8a08dc039019e132c076854f01aa26ec289801311ee149c23180d910ae1e5c15440ed819e038623991c481ab0d844508268819f00e4155800b0cfe004c47b89bd0a2a0aac00585350aa208d43fe40af8a260d5c1bb407d804e0d544c7406f8026371201cc06f0072004c03e80790ffe39443c6811f097203b203ec02711e2263c4d28921040e26a203cc53106cd01be0098dc50556002c1bd803906c2009c009806f053a0c4445e89d702c6145403c8551238a03a489082e305e60bb431b4079804e275c3fe87ff0f1a047c1c7914b13321e6c495406f80f2004c01c80270556002c3fd91c502ee145401389d700de154203cc039004e004c39789d700de26d4591898f06aa23b2037c7fd0ffe393c429878d071e017c039835517e22c0c4be405f804e08744c740398072004c155800b0a9e017c29381a500fa01bc2f680790996438c4868463194605a203cc2ab001600e42a7801302c6069403e806f0bda03ec125807909ca38d40578cfb022a045c06781251a5238743428a2e815f07fc48283e51c3901e60b1805f0d9e01be0b1805f00260aac00580390a9e0694037837b06b20e640ba81731d9236bc03ac3c5145501be1c0835906220e6202fc54f0026069403a8039238a153c27081630556002c1ac807d00f203a412e890d00de38d4424849301aa1664216811700bd01e601c81630556002c295871102f21aec03c407588e60aac005803900fa153c1e084e70bda38d4486806f83ce378201cc1630236153c0b580130556002c0d2837b072e04fc14e8039015e1cfc03786c305c6132c0d3828d0462119454b8074815f0a741cb837b06b202bc146846109360bb417a80db81c21f02057c29d06f60d6404c829f091e1c7436f86e521fe28ac032801904a2325a037c54f0556002c0b1811b0026069409f8039053a0e5c1bd83590e7e1b0c24182e31cba0b741468461026206f45a682131cfe14b404d89d70a2a15443ff878d030500e614e839706f60d6404c806f00721db40d48663025205b204cc22101b6101c0578098827f058c08d80130556002c2a781a506b20654105813e80eb0b1415a8a2b00320ecc0a0807523ad04fe39f86ef0906373403c406f82d61cfc89086c30bfe006c0c782e322520b5c1a1813f04420064070806f02ca09720c7d1210bfe006c19b901d01b6038408982628237058c155800b041606540b180130556002c2a787450e7e0d641bd839701d2046c0dc866b05ca0a342309027031e3bec72e411b82f21bbc03c85790af6046a0dcc29d06b21694502912c8237423c15088cb02360b5a0cac2ab0016065410581628357181c3dc41a98cd21b8c52d41958a9e05ac0b182ab00161cfc2958179051605f41e68a2b00c905e62b8857303bd05d687982cf221105a60f987dc82cb0f040fd41638a9e004c0d1415b850a09ec48c4155966e123416c4147a27a1ffa082c9a512e209fc49040ed923a1fac4cb40d59926130408c40d181da429a05dc15b2159028e05a80d08117265423c89ba80e7051c4de405f83e233ea028c4b91329004e00982ab2222002a025c3530a2a0612019c0a312d9004e155800b0026153c082807d03520c2c039401381760aac005854f0d6e0aac0058ae700a2004c298803300960d144dd89b51a1a) (q (ReplayFast.packedGroup 6 0x1454052878d094620ec04d8daf21c60dcc28a80f880fb002c03e80ad02b314544d489a112a645ac0e540ad8056100c29586fb0016153c05683cd0a8600fc4fa80c701ba28ac00c837d18ca3a843cc83ab10b241ac50840ad934a266c4a589c520b6451203ec51500fa253c056894880fb01f44cf40c39a5e013406189bf1a5e01bc01580ff009a26aa061c02b009a26e44df8301018504ee108803f02fa093203cc07911c904e6476864911c9029629a80a4819701344de40bd8422009a026c013009a254203ec4cd02f101e68b488ee80ab1ffc1d38138809b01e403e804d124e01544bb802b04ce082c49f40418f1a0102043c087052625b2043c8a7116901f64dd80790056021c03e89a722d20cbc4cf407d819a01f2043c05512ed01e68dd805580aa01e4105802a80f3015489280791a5e358402a40799a5e015461a8079134e445c013407990ea26d403c8281125101e62988563124d015605e80cb06d602f40b0871b00aa15341ce872f186a01e4013870102b101e61558087069e153c25191c509c201e46b487ff027608a43c687751319058605e8d2f01971c2c01540bd8196066405e81628197153c82389bb001605840658701005602dc24e89510056269c8b48211133d059e2fe8980819721d4065895082c730d44da4161986a24fc493826b136904fe29888968263471c2538cbf1aea07b46b74125a19e222a087d07f228a297a084c115024903fe29586fb22aa100c1e682c081cb054c0d240cd8066004c0728033002e004c066895300de253c298802b041606b44aa863f06da060c117868310ae39442da40e58332251a066c033002e03fc015403380661c0c0654033806601bc01580cd136e082c0cc894104ea25e2066c02b0946033408791c4819b00ac295838b02f614c407382251a0e11740a784ad0ebe200451f40a7816e18c41b18e7480670664053806f0a9e1d140198978814f01bc2a7874500561bec2958777124e029c0a9893e814f099c4bb406f814e0334015806f114226ea066c02b00de2284065c15500c3128c015854f133e018419140a780262542037c01300de254203ec02b137605544cf88f7141a0c8a037c54f034a00ac77e806e806726f4251802b06da26ec0e98323006501be037893f12ee00ac0d481e7161e0c8c4cf406f927e25dc337802b0a9e26f402689bb0e860be4262404d860200aa019c2ab0a9e18f48e284e10d6238e2015c9950066004c02a802b0a6a01344a9820d129d01360158535006601343ea89b4809b01544dd4033806a30d40194035809a00cc037837b00aa00ac29a8035132a26f410d916d041226ea037c01312a2015401581910a6a24fc4ca89bd13760d5c1048e4f10a6057463290691606014c0a380cd0196191432186d50c1615ba02ac027134e01bc02a802b00f21ff47278bf112c901be01389a700fa015403780790ffe1e340d7805080fb01540378033136a1cbc1ae9159127e09c4486406f804e269c02a802b014e01f4288806f12c9029e01580350522029a056c4cd0641029e4ca8055127e26f41b289b480ab00cc61a80330056009c02a8091006a26ac02f82350f1500d64ca89bd124e00d425c4055804e269c02a80330e7200ac013818902e601cc37781d11b150156019873906ba00ac01391590a2a015449f890d04ca249a02ac0130e7214d43008627238a1a542a8863f0ffa1ffc429878d20d2286201ac16302e900ce738802b91ee06642a781a5002600ac01a838701ca00cc4a3894f04fe30ac48a403381ca0e1c019896d037e25d429887d50f3625e448c901d032900ce013830b104e0c2c02a8033132501562748078806b00ac1988035004e056401a8531005224d449e879b122500d601a89770a2a009c02a8205127101562988109015a029c27c8055088a22fc3fc89b6821301e43ff88090f1a1d8c8a288bf1f8e24bc0e08936815b02b4053c0a7126902b62a9836904ea074c4db40a7927a1f544a04035814e02b401a896d12620d944ba40ad804e24e44d28365037900d6053836d068e145401a836302c20db4299855321a204fc0e98641136d029e0ec8942806b14c405680e7026200d44448055815a039c222844112c6059c4c2403586da1be41a380270aa61ff43ff880910a61e343b18187030a0e8c04d8309055e01543e481c5042e077c11f8383036a2852015c02b083a3aac4bb85150a9641741ff8051004e26f43c687ff0f16214c37c85331a322b8c27684a5134d00ae19880a7002600ac01a80e70cb629cc0e689ed021224fc1a7897706d20e444dd87f9132900d6015834f004e039c2a5803503d2075c4b889a9037a1fa44d583410a6607aa0ebc54b01ce0d3c28a853103ae25b44bd89790682082437c837510ae1ffc11787190aa218fc17541d78a2a0da44de81618a62152c07386f90262058442d81d3098a34642a8863f094a10fc1ff909509da1f3c0eb839082c302b4073899712ce11041c18161131107ae078903282cf0e0c0b0cd0702ce0584779822283d3145401381e912e226a43f489ab03a6336a0f4c0e70a9600d428a81e912f60dd41738ba083d3145429881e70aa500d628a8027126a24e44988943128204fc298836d098a1be442d82090aa218fc1758d188057004c01383630c4e00d449f831913da269c013802b06c6189c01a86ef01ce) (ReplayFast.packedGroup 6 0x1340c64051806645a4020802b001601344d1899d0a6601544cd80e907823dec4bf863f089607d42628617123e01444b74055808201340199169134603ec00580cd00f202bc02580930826452448f40338082009c012802b00aa00cc4c484cf01f100ce015805501f2145402a804d137e00ac066803311f1015653689a109a2078a028c5ff00a500ce0ae80331b5d010601380250996002c28a80cb0a66010402889a708e6149c23189bb09b6036443a87ff0aa611342288ab703963bf409040518a2a132c25191c521c626ec29380550645010643a86491329009e01280270056038414b8025004e0d3c07089a7001600ac26584a3099e033406590e311ee0574052878b01d2100c30c81810cd6063c804402780820d7400580250a9e014402f88a10e72009c0d1916505f6438a02fc515019614cc030870100be11cc299870100be34bc0bd80bc80c301340398875136a259422888ac80a301041ae800b00a22284048873900c2456443a892704f21924483405f90e226d42d8892680a3032c29980410016153c43a89b50c9216c44ca8051124d01068dd802b0a561bec005854f01c900ce3c5814a804b145402f85330aa21ff41a786f9008200cc012800b00de01f41b8829908761f1431f82170f3a23da03ec19911cd01be28a805f0a6615444048763006601bc45f897680df255c4f687d080bf01f4012802b009a26fc8b4806f00be268a03ec025008200ac29586fb001601340a988fa808300cc012853501f6002c125804d0a2a0d3c0a38551026e04cc3ff8c170f1a430461884fd107500ce005824b004a03ec02085330a2a15443fe87ff0f1a20ec44181370266022c47b80331026269a029c0b71d1501060128053008200ac02689bf00be01be28a800b009a01bc51f80cd13721ffc47d878d1ca2283441d8bfd0fd625ec04d85ff1d1624aa020c0410049014e0298025008200ac026805f852e26aa029c025005614ac00580a70a2a28fc3ff878d1076026c026892b094600ac00580e91d4204641158b2f02110106005805f009a268c4d58179102623ea012c02523760d3c28a800b1376032c29980530aa217fc3ff878d1076026c43a8e8b2116249a012c0cb0a6600948dd85150aa21ff43ff88530f1a20ec04d887521161924493800b0e023a2c426863112b500960658533008246ec28a85510ffe1e3441d8883004a04cc03e8533211614542a887fd124e002c1c0854f043601448b6880b027101f629985510ffa0d74005824b0116217406180a910da002c07b811080a31bec318807d0345010602085150016014429985510ffe20243c68763069e20ec44191450136028411480531cbe2f6c2ff89f7123e3a2c209407d82f60e0410d835b1d160d0c05c82a301d61432028c04100be01f43c98851009a272c4df4041819614cc0288087008228fc3fe8853109a2572028c0cb0a660144043c7010a2a15443ff878d11064514114908b123d01462bf84a3019614cc028804110de25bc845891f001601342a7821b049242348bd889f204e0c5453182fc80fb1c0428a804d021e21e202fc04d0082268a028c0270a2a01444d385310aa21ffc3c6805f004e269c050815510de19244c6405f809a28740aa807c80a3145400580610a6615443fe87ff10a61e3402f884d00a20d1c1b68577028a10ec36983030c7e0314043811b0296224a043c303010d031602f884d009a021c4b1828900820c3a043c6350015017e380805e80a30184043851500c214cc2a887ff0f1a014469780c39016002a043c5150a6615443ff878d010d02b62019002814b2fd44c3403f84fa0a0c47e40359312024c4c240178a4e087c00b90088017002c49f40179a822fd41d980a4801700fc01a80cb0016005c0bd80ad018602f432489a7132a228419187e11375030e07d864901861c040de88a113761ac48b48e8d123d030e020899e815b00fc06580c5136902868a289a0807f00d4005819910e900d62a7900b01960dd4005801702f600fc01a80a1006606b431f822f10ae394428b84c512e208444b740a18016005c065803f006a0dd40bd886922d2074c091886f099608443d3403586a2144c1ba8533009a00d44368869041203c40e280fd056608da01fc0cb06ea14cc00580170a9e02b401f834704ea030c01981ad0c7e08bc7958857060a1e3407380a1228a267a073c9a50b52258a061c00b04ea21dc43985a30dd100fe00b886912f200cc073803f12e102b6026803510e902960038176807f03fc01f407d809a00d43818027134e14c42898ac102ca22aa020c0412289018628a804d006a009c4cc8879027e0472005c8f7127e34bc03e80a50056002c14b806100de269a030c4710e060184289802b01f6269408188c50996112c0b3400b8a6a002c01580c300de02b44a4894b0f960c9415440c3801603ec056894f01e62522056d169133d029603e8d2f00160294037802b009a25544d591691346136c36740a580fa34bc005802b01f601344aa89b922d2040c4d184cb043217f436789aa80fb34bc061807d014a01bc01580ad01f30a5c4d440ad80de00ac450830101fe24841338970814b34bc061807d001601bc015815901fe269a03ec07d014a145405689a9136e0f0409788c4815b1454015813b0602269449089c5118a112c42b81351301029600589510056)))) (q (q (ReplayFast.packedGroup 6 0x3812018c0250806148c0a480a300621b1c75a407581d2026403b80750231040e35385c30dd504062af802481eb0e248a7406d80da096a077c5951071037e00e80db9d6a009205fc0bf0bc9002e2e788190fc6002a06bc4030a8603c206acbd3001a3692069c5250e6e158205cc0b901a631540908af681a7048c08e8afe817302e457d401782f6152c00b4033937625dc493826700650106069868b0e5a010474180b70eae0eac009811908da05a2067c0bf1b1900d601a828510e503362918fa4818f109415d404980920086010905709ad031625a8ffe817f00942cc8595011e007205ccc51023e31b204fc09f19be37cc08f8ff51bf9028605c80a10252049466e40b99bce336436d8df08143335c08f8dea813f337c6f681291be502760748b60812b0fa43d880cd07a1024671a811f1c3901be0378e0d1c3a04a467d406f80de381c0918ce880df046c09a8cf480cf149c00e401f8a322682001c025003a148c04a819f003e019c0f080910bfe21d4493809f00061ee44dd4003803a02540cf801f0a46019c0f0809116ba1bec2ff853f0806000c00d847e80cf025400f819d033e019c4d388f710ea24fc4cf80db124d007e00e819d033e01bc00f4067803a024c04a819d0f3e26f40cf8063003a23dc43a8927133e019c7ca40958e6a26f40ce873b003a26ec36888f6811704f40624087912a2112035c68301a9007e03185410dfa007429181a106fe3bbc080835b0b7e007c50584df09ba01ac201850b010e1a9c4f140878a821bf4291850b1b72417c35383a9025a28f2035c01d0a82282c284801b0bfe36e41fa80ce803f018c0d08eef020216fc38b8541003a148c00f85ff0c3a18bc201801b1e2d018e00e806b00c626f45ae81e109ba068410d801d0eee0dec04e8eb70402021c00d868318d1021e0888013025a1aaa035c06304360074003806b01de03d40d0835b06f6022c1a18013025a1fbc05c823f1d9a3ad2035c0630a1a0682031c9bd003a1ddc291853f16ba02540038087013a018c03580c716c202847a680bf16b2350405c83bd102e24340998c8a80c7021442e88df025e018c67a406b803a341463286410f2e01ac4a04095937a007406b80c7136a025447b40d78a46028409d4087803a2d74201853f137a1ddc291800703420d6c8ac808713ea073c04e80d7012a031c05080df014e458c00c40d781ae217204ac0951a09027600e88f50da226da043c9bd00e605cc3778d8b1c5e3c34083812f013a23d200fc9bd0a820074291801f061a158427182e907f1007e0d089bd06fe0d6c1cc89bd1dde0d6c00e85410a46040c2b0801f02a61e4200fc1010a4615042b08317010a0d6c1bf801f057a459c0438ee702a1040e4de835b1dde150400e85230ac2040c120815388b60cf40a8ceef020216fc2a085230806089478b84b118e9040e4de8101003a148c2a0831b1dde16fc00f81b722ce100c0d98f17019f26d403ec07d0035024e29f8523019e20a488d865f0e7a40a440e80f50116024c34b86211072040a037c5230e7a40a429f835b0c5242cc8b38b591a82194432b859907ea02e42be83bd09e60ccc03787f10bd505368d791b1120500fe01f890304f224620a3c427028d052e68f8cb3024234820a3c68d004d02fe17780bf1a81051607d8a01006904fe02c901880973c2c3ed804a80e701cc4d3413b87d2350209ccb371b721dac74c400f9e8a003a09bc5c1108103f601b80cc806b04dc07e887f006a226a07ec0fd118d04de50b80fd10e5012e1e9804a826b0f744c341338b96261a031c063130d04be227898682530f644c3412587ae261a091c3e3130d04861f38986823f0f944c3411d87c2261a019c27f006500d613780348013276400440418d0e0102030c32d00c1046e1ea89868223086c1ad837b068500a64bb80290299043e349805310e50426236843d110d040e2de80ff93c20f4207ec283050e09bc5384027804e0ff44c340f987be261a07bc59f1e3503ce005829b16fd033e29f80ce81e3188484e89d9232103ae486815112ed039e0cd802481b3149c28f83570f1a394406c818717fa140418340e588fa28c2070cd6b0c4a211439b85930a4a14fc092409181263e6c0488b6081b7461457740d58d0a3902066c3bb1a220ee2065c57514c1031623a81e508a9030e29280248107045c0dd842d074e020a05ec58d03ba162a009c5230806004a057c19f004902a61c081d4812f001404b919b199d029e1e683c509c502961fd91be8143100c29f8489087d024e291875916b102464038dbe811f148c6a0408b82fa036c3f7800d00f1021e00d80bb121601f63408c8a80f30194514806f867a0cac00d85ff193d018619d800105a5017e08f824d0acd01562cc878680a719dc52e867d0d0a38f2028cd9503ca331a026c0b70c5210b2005c00b08ad012e0058452808316547e0403584e209b445b401d80160072019c5370df2147c3a584791c9e214c8918c65160641a436b84a909da023c0b5402b816e2d62013c16f034e009c0d883d91c11009e1f28d42804b002c4d740138a7e142a005c01312a2010401282530015009601980410056009c01284cb00a217f414b802b0016013409f8055006a133c4d2844b03ea185c0c189210bfe014c094403580aa03ec00589851302033406a8035009625ac8a4891a80ab) (ReplayFast.packedGroup 6 0x186674811f1c21017e201809902e100c602c8dbf0062040a022cf5901b500be6bf81251b05008620f91ca8037001c0564001800202d4001400180be068400d831d000202d4054815f0baa1fca00dc0a900020054080805f010a02d40af85d50b7a3df42f581130b3633e43d14001800202a402f808502aa006c05080eb00420e0c0d04021853a41b4855401b8152001c054805f010a00040aa831d00420e0c05a8015020200bc4f38193026e02cc081843f081641940a082a5059a0114060801a805f0c741c1817b002a02a403382c90b8603fc0cb402180be068200dc423021d000608080b50006017c0548001063e07f4042809e80030074246847d0916000418e802f00c20d7c16b83390025000600e8ff500be123423e848b0152021414e815b05b600040ae80210bfe006c009402181760084485415da2ce2cda0adc32b065a004a089c1fd013d017e00e815b003a017c0338ea080bf00740ad80a90226040400a801d00be0564002405f8bda094c02f90090932023a0a5c24d02fa052a0a4c0590291056e7fa8005020200540acc6990d2e17fc00d821e829310e46df8696827b016446e8dbe824f040434c40e5807a369485a80e5200d046e0478403013200a440b83fb012903f62578012818f11f4009409581c6004c01e83bd0aea15c4446846e8103016401b8094805b0fdc01640258b7a03a420182ad1fea04f2004c009004a020401b8149003a1bc408140098102009400480fd022e00dc09680250102002414b80fc801302040128037018e049c0738007003a033c02c8b43006e0ec408d800902da3ab2093c081004a00b601b802c818f118c093402d805a045c09640818102031c00383bf0039020600e802502b2046404080990082040c0ad868b0009056e01281590232031c04c8fad017208cc00240c7804a056408c8007007a41441de90b5020615d405c80130f7a108404c83cd018d0566089805d00ca026421b8159003a00a4071812d0022001c28591bf079603c40024159886e0264089805d00ca019c003850b08ce093400e414b88ce004a02dc06700b50206033802920a10096002801d02b200940a5404d81ae023a012c04d022a044c04c80e9011e040c129802501010566013811701bd05560fe831f0141025627a809482a7119c27140c1818208e411e84bb21be083c1db831e81ff017407f41518b922084664406980ce01a20a5c029085a10ac34684fb0081033659b90450162033208dc02902fe39ca069c5bd017d002608d85c3001100960698024819b0334012408f811e009204ac095004903f607e8024827304e4012409381260092007c00f0049018e031802481c30384012413d9b720092009c013004904ee4068024826b1b4401241338f3e0092096c8150049046e2908024822b08ec0124111839e0092084d029004902360468024820b271c012410396c20092077ca0b004903a65ae802481c72d6401240d18e260092067c53d004902d626c80248153137c012409d89ba009204cc53f004901f639b802480ef1cc401240758a820092035c73d0049014e39d8024809f1cd40124049833a0092020c561004900ae2ae80248053148c0124005800a26d2010c06b054e389200ac55900490016012801d002a00145b0809d015e19c401083c30a46044c57080dd00ba3a841d5801900a61f0429f89d90b1e04240144021804a0074291800516c200540898ea1022a01743e0805301f60084015867d0d0a38cc0918cfe8057052c0158dd71c4217a4676402b8cf638640908cf08043009400e84030a7e148c03b86cb003a0ecc2714005804a00740208b59022e009400e804116b2001407480b4800b009402080750092007401585231a82100c00a867101f617040cf855f076a00a40ad807d000e01ac04c8d571afe33d47158005009e0082024c025003a2d6401585231a82100c00a86710172067c08980070052056c04c80490d061a1467e81231c61012607d8d51000a012470f8cef0242385a024c681009233b204cc0250a7e1e0c2d391aa80eb009400e804116b2148c6a083a9033e17041e289d9145605f4009846d21ee0262020c025003a148c2ff801b00822b847508075219501de003803880eb17040044041822e01d400e8015084e01042ff801b087a17041da80b50416009400e84030a46001c00983fb020601dc0548072816b00940cf809880eb009400e8015084e010426e80030132009400e8015084e01041f8855f078a28ac26e8003016e026c2ff801b0bea18fc20185230ce2082c4de80750c56168408880d106962434082821506061c9a03ac0250a7e43dc8c781c28083045c0134015804a007402080cf0a7e100c04e8075002a0fcc1f582ff011e165407780ab004a02d429180e3145504464bc81ab1231038e8528f4a819f19c406785b9017d033e4178040813b027401240418ce2038c2dc804107de02fa020c02501c614fc00e8a0b019e00941f983c5087a0fac08c808f14561654077849902fa0102067c025003a038c29f80cf1415038e01280af003a148c338811116c216f407185d50226001c3e08f9b002611a44f1802882230074083c02516c20fac0898eb4807300e472240a3804a14fc02c83ed1686205a04cc671003a02dc014407780ee026467981251a01026636d81291c4501de7078ce7023e)) (q (ReplayFast.packedGroup 6 0xc600286c6804f11c40138783041e0002013c027020203e2017c00f1e4100b68ad8000805701ac8ac402383ee0002010c8230001007e2ed8000803718a48b1800080331a2c02f4013800a236a007c5e30001002e0b9800b002202a4477815712b9001e00288b88003000400e8efd01260022000c001009205340034001800a0264000801d0052100c3148d411f361dbc007869900d60682007c6570d163fcc1fa80e88003001400c800110fa195c2bc806b015a1a542ec8f5b1152017a000c005003601ac00e80e9010e00040078651003e27642be801308d2000a00fc0290c4201546a0400f800a01ac0748099201202b41f7800e8037001443e4019800a038400e4015800a2f52004c0050341001e002801d0032217a002c01d000e00243128004800f001c00a80750009005600a83c1000d0056073800511ee002431489bd015e00cc4de80e711ee04d44d44009800e001400481070d2500260028007002a02a400483a7004e1a2c0824015800a00a400a86990b720424003800522b606e46d88698802b18fc003800500ea26f401480e700fa23dc83488570f1a3e6c057809b00361f9c00f81868013001c038807b0105001e00480150012040401080090202001c07c402182be004200ac1010045001e00e8015000e008200ac015001100860028021001200ac27184af01da049a015c021001204040ac4021801204040108fef001200742cc8015004600042ed89d908fa052c08c90070012011c008402199a23b840718cd1216a00340328009005604042718021000e12cc008402381660fc400884bb00590046017802300220164022801c805f004408b801100b20024011800700ca00ac00a813d000a00e434b402d82920012011c011000e008c00480810146044401640238d8e00460118011005e007467a812519d22c4c018402f800e1b6c08f8e0718d200bc00e4031800e00be01780fd09c500be0628816802300445898d030046001c00e85bd017e00c406280368023008c003801118d23894017801d006300a42de8031018a03fc804402f8046034c0628c6900710046011802f002203140698129189a00e600e80378b7a00a404784030d0e035c0b840118046002c00e840f01a63fd433881db002204340794011818a034c7df8007173a0044018c0c501a600a434380e51f3500be00e812900c2322c0118007005e031c271402f9916001c07e402380de008c01780311c4a048c68140318242047467a402f80de008c0488cfa8047008c0678111008200a4770402381d20352005cd7f003a002c01780231af62f145e385bd082233040918d810fee00c4343811a8063002c2de80231af600bc5e38bc5082233040918d81018a1fdc008c0290d2a00e420f80ed002200341d980a4801700bc014840f004635ec5e28bc71b06047c08e8cc11b0200dc7c880591f8a014409e8d891b16076c03f8d870b0616cc07d8679001500be0118d7b07d203a2011c02f003a00a4011839b178a04a466085bd0062013405f402f80460fbc059402380461a146c14023805e360c00e840f007a3304011804a807b007407483f1005d00d6067809d01dd009603580ee80370d5c1a589788033076c00d802500a23fd400c800d00ba0f14081803d007e0ef40008009006a333201fc0250032017408181db00a23fd400683c5007a00fc1e780b5079a0ec42d38ad7012900d687b8bbd072e00d201fc59f015500f604c8575077a13cc00080b88033019c002801b03b600947fa80430782269c1d483c3016a0304009801908da15f409583e900a233341cb80670806208401a8d8f01ea43dc12d8477070204e437a813102a1006601281db1fea010c00d8051199a0e5c03383ab074e00640428427145602c4066803f007a21ca042c0250036076c7fa8043075600640288ccd072e17ec0428097011500d60ed81450069022e0ed887c810b037408c4067804a006c0ed80991fea010c1e180b507560ea4201802900d6030400980670d461a9c29780190902021434486290206037443e4085803601ac0ed8099004a3fd402183ab080600a406083c30752019c35180b500261a9c297848100323e6c51580b110f9019e84e8bbd0d25010e00380250806026401481db0182010c00083fb0109010e00d80070182004c0ed802500a23334201800915520e5c41080670116048c663804302721e0c233809793f20682045cdd703ca2912033caa9023a07fc522405180b23f4a012c02903b63a8409f802500360404013402583b616f4012403d812e20843428050803700a40ed80e90002006c0bf817d038e17fc7cd808f007a029c00c401b81d2076c00080a7080600a400d809f1fa60fa40458066813f03a40ed8001014e00a475080a1203202f200dc01b01d2076c89a808b0026027c1f780ba803703a40ed8001014e100c00d80110196406405b81390179032e06d83e90259006e0ed8001014e100c04c802914563e6c06d80f707d2022c04280a5003503060be8065145601e205ac9d90752001a012c0251e8e1ebc2ca808e8143023c3b580da813f11ac0a94069816a01a203ac0c1013a01dc03a865b013e04ec2c280a1221600740148403231d030608a801c816703a400e40ad80d61a5a050c0cb027631d204fc0770e41021601480950b1e39140108011001a0292033c0a50025) (q (ReplayFast.packedGroup 4 0x1c068805300c5001e47b801d001226ec09a8007127e04cc4de400780160234727813501920dcc747818b134e053c003804f1379000e00480031376089c00540038016014c37d80c3000600741e0800701d2100c0978c690965002e0028874800f00d40084001800a002c03a89bd003a003c009834d000200344d3806b10ea09f41398927127e00bc3148007043618fc4b280210be21c9a009c00100fa26ea007c00100d625da003c21b070201b2000c01d000a0004005800f0d2e003421e80b307d20fc401689a7004618fc03a80db041e084c181803b03920c5c2118861000e0d243938012801b0f04005c099002a01ac005801d004a12ec008400b802a0004005802b062a0de4193906d002a0004005806b062a344a005c099002a007401289a7009201ac006800a802b001443a80050342006403e8005034200640808077001a00744de8017133e00544d38537137625dc06c88570f9e3fe44fb82730da601cc181914d127d0056002801500d2016c0444017801a267c002801d034200640808143028e005a00cc0050022064c085842300ae3d62006c02708e20034271801d003203a2006c01d013200140068027079a01e401b400d800a0264013801f08e23b8485a8cd10052003400d83d108063e6c04380f0804f009c018814301bd) (ReplayFast.packedGroup 1 0x1000601244bb400180020a240054001800226d2001c001136a001400080090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33682 : (runProg 6 (evenMask 217) (s33682,get4 s33682 0) p33682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h78 h80 h83 h88 h99 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have u14 := (R (R (R (R (R Z4918 u12 12) u60 60) u76 76) u78 78) u124 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s33682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1009,Z5336,Z1009,Z1009⟩,⟨(R (R Z1894 u33 33) u39 39),(R Z6426 u83 83),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2742,(R Z7741 u104 104),Z2742,Z2742⟩⟩,⟨⟨Z190,Z4789,Z190,Z190⟩,⟨(R u24 Z1217 24),Z5555,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2166,Z6656,Z2166,Z2166⟩,(R u24 Z2853 24)⟩,⟨⟨Z357,(R (R Z4940 u12 12) u76 76),Z357,Z357⟩,⟨(R Z1412 u83 83),Z6008,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u109 Z2322 109),Z6872,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z5015 u12 12) u76 76),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1590 93),Z6180,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),(R Z7382 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3811,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),Z5378,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1957,Z6510,Z1957,Z1957⟩,⟨Z2772,(R Z7804 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u14 Z262 14),Z4819,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1287 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2188,Z6692,Z2188,Z2188⟩,(R u113 Z2921 113)⟩,⟨⟨(R u1 Z415 1),(R (R Z4960 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1468 29),Z6048,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2356 109),(R Z7010 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3258⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R (R Z5040 u12 12) u76 76),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R Z1735 u33 33),Z6238,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2555 113),(R Z7521 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1143 u88 88),Z5427,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2041,Z6554,Z2041,Z2041⟩,⟨Z2796,(R Z7836 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R Z297 u78 78),Z4867,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1341,Z5801,Z1341,Z1341⟩,⟨(R u99 Z2230 99),(R Z6778 u64 64),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z2990⟩,⟨⟨Z505,(R (R Z4977 u12 12) u76 76),Z505,Z505⟩,⟨(R u93 Z1498 93),Z6088,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2411 109),Z7093,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z3312 u124 124)⟩,⟨⟨Z929,Z5193,Z929,Z929⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6284,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7553,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3585⟩⟩,⟨⟨⟨Z141,(R (R Z4736 u12 12) u76 76),Z141,Z141⟩,⟨(R (R Z1199 u83 83) u88 88),(R (R Z5503 u60 60) u124 124),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R Z2107 u33 33),(R Z6618 u104 104),(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u103 Z2827 103)⟩,⟨⟨Z332,(R (R Z4922 u12 12) u76 76),Z332,Z332⟩,⟨Z1363,Z5962,Z1363,Z1363⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6840 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3041⟩,⟨⟨Z550,(R (R Z4997 u12 12) u76 76),Z550,Z550⟩,⟨(R u93 Z1533 93),(R Z6138 u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2482 u104 104),Z7209,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3337⟩,⟨⟨Z993,Z5314,Z993,Z993⟩,⟨Z1835,Z6384,Z1835,Z1835⟩,⟨Z2667,(R (R Z7617 u64 64) u83 83),Z2667,Z2667⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3764,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1035,Z5342,Z1035,Z1035⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6434 u83 83),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2750,Z7748,Z2750,Z2750⟩⟩,⟨⟨Z194,Z4798,Z194,Z194⟩,⟨(R u24 Z1221 24),Z5576,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2175,Z6668,Z2175,Z2175⟩,Z2868⟩,⟨⟨(R u24 Z365 24),(R (R Z4947 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1424,Z6016,Z1424,Z1424⟩,⟨(R u109 Z2326 109),(R Z6893 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3195⟩,⟨⟨Z724,(R (R Z5019 u12 12) u76 76),Z724,Z724⟩,⟨(R u93 Z1594 93),Z6194,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2527 49),(R Z7396 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1096 24),Z5383,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1971 u104 104),Z6520,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2776,(R Z7810 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u14 Z267 14),Z4828,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1304 u81 81),(R (R Z5735 u60 60) u124 124),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2205,Z6704,Z2205,Z2205⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z446 65),(R (R Z4964 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1486 93),Z6060,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),(R Z7021 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3263⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R (R Z5045 u12 12) u76 76),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨Z1750,Z6252,Z1750,Z1750⟩,⟨Z2574,Z7527,Z2574,Z2574⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1147 u88 88),Z5439,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2046,Z6562,Z2046,Z2046⟩,(R Z2811 u39 39)⟩,⟨⟨Z308,Z4875,Z308,Z308⟩,⟨Z1345,(R (R Z5851 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2238,Z6804,Z2238,Z2238⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z509 u76 76),(R (R Z4984 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1502 29),Z6096,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7121,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3317⟩,⟨⟨(R Z934 u81 81),Z5212,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u99 Z1800 99),(R Z6350 u83 83),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2644,Z7559,Z2644,Z2644⟩,Z3596⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4740 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1204 24),Z5523,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2121 109),(R (R Z6626 u64 64) u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2831⟩,⟨⟨(R u103 Z336 103),(R (R Z4926 u12 12) u76 76),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1370,Z5976,Z1370,Z1370⟩,⟨(R u45 Z2297 45),(R Z6847 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3045⟩,⟨⟨Z556,(R (R Z5001 u12 12) u76 76),Z556,Z556⟩,⟨(R u29 Z1555 29),Z6146,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2495 49),(R Z7277 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3352⟩,⟨⟨Z997,Z5318,Z997,Z997⟩,⟨(R u99 Z1846 99),Z6394,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2677,Z7690,Z2677,Z2677⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3771,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1039 u83 83),Z5357,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z1925,(R Z6444 u83 83),Z1925,Z1925⟩,⟨Z2757,(R Z7758 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z221 65),Z4804,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1225 24),(R (R Z5595 u60 60) u124 124),(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨Z2179,Z6676,Z2179,Z2179⟩,(R Z2888 u88 88)⟩,⟨⟨Z380,(R (R Z4951 u12 12) u76 76),Z380,Z380⟩,⟨Z1440,Z6024,Z1440,Z1440⟩,⟨(R u45 Z2331 45),(R Z6951 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3207⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5024 u12 12) u76 76),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6212,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),(R (R Z7493 u83 83) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R (R Z5405 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1975,(R Z6538 u104 104),Z1975,Z1975⟩,⟨Z2780,Z7818,Z2780,Z2780⟩⟩,⟨⟨Z283,(R (R Z4846 u60 60) u124 124),Z283,Z283⟩,⟨Z1311,(R (R Z5758 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2218,Z6713,Z2218,Z2218⟩,Z2965⟩,⟨⟨Z459,(R (R Z4968 u12 12) u76 76),Z459,Z459⟩,⟨(R u93 Z1490 93),(R Z6072 u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),Z7054,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3298⟩,⟨⟨(R Z907 u17 17),(R (R Z5049 u12 12) u76 76),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1755,(R Z6264 u104 104),Z1755,Z1755⟩,⟨(R u49 Z2579 49),(R Z7541 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1155 24),Z5464,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2050,(R Z6602 u104 104),Z2050,Z2050⟩,(R u103 Z2816 103)⟩,⟨⟨(R Z322 u39 39),(R (R Z4891 u60 60) u124 124),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1353,(R (R Z5869 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2253,(R Z6811 u83 83),Z2253,Z2253⟩,(R Z2998 u124 124)⟩,⟨⟨Z524,(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124),Z524,Z524⟩,⟨(R u29 Z1507 29),Z6114,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7146 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3321⟩,⟨⟨(R Z957 u17 17),Z5257,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6364,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2651,(R Z7586 u83 83),Z2651,Z2651⟩,Z3618⟩⟩,⟨⟨⟨Z174,(R (R Z4745 u12 12) u76 76),Z174,Z174⟩,⟨(R u24 Z1208 24),Z5538,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2136,Z6634,Z2136,Z2136⟩,Z2840⟩,⟨⟨Z343,(R (R Z4931 u12 12) u76 76),Z343,Z343⟩,⟨Z1393,Z5988,Z1393,Z1393⟩,⟨(R u109 Z2314 109),(R Z6859 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z560 u76 76),(R (R Z5006 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1566 29),Z6154,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),Z7310,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3359⟩,⟨⟨(R u24 Z1001 24),(R (R Z5324 u60 60) u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u99 Z1853 99),(R Z6406 u83 83),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u49 Z2682 49),(R Z7706 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3795,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u29 Z1044 29),(R (R Z5370 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,Z6496,Z1940,Z1940⟩,⟨Z2768,(R Z7799 u104 104),Z2768,Z2768⟩⟩,⟨⟨Z244,Z4814,Z244,Z244⟩,⟨(R u29 Z1255 29),Z5648,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2184,Z6683,Z2184,Z2184⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4955 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6034,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6985,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 Z811 80),(R (R Z5028 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R Z1654 u88 88),Z6220,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2551 113),(R Z7499 u83 83),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3850,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1131,(R (R Z5416 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u103 (R u99 Z2020 99) 103),Z6546,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2784,(R Z7831 u64 64),Z2784,Z2784⟩⟩,⟨⟨Z292,(R (R Z4856 u60 60) u124 124),Z292,Z292⟩,⟨Z1323,(R (R Z5786 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u99 Z2223 99),(R Z6740 u104 104),(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z2978⟩,⟨⟨(R u14 Z477 14),(R (R Z4973 u12 12) u76 76),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1494 93),Z6080,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2395 45),Z7088,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3305⟩,⟨⟨Z923,(R (R Z5053 u12 12) u76 76),Z923,Z923⟩,⟨(R Z1760 u97 97),Z6274,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2602 113),(R (R Z7545 u64 64) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3885,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R (R Z1195 u83 83) u88 88),Z5477,(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R Z2055 u39 39),(R Z6610 u104 104),(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z2820⟩,⟨⟨Z328,(R (R Z4901 u60 60) u124 124),Z328,Z328⟩,⟨Z1357,Z5954,Z1357,Z1357⟩,⟨Z2269,(R Z6831 u104 104),Z2269,Z2269⟩,Z3018⟩,⟨⟨(R Z533 u12 12),(R (R Z4992 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1527 93),Z6126,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2468 80),(R Z7157 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3327⟩,⟨⟨(R Z962 u17 17),Z5303,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1831,Z6376,Z1831,Z1831⟩,⟨Z2660,(R (R Z7608 u83 83) u104 104),Z2660,Z2660⟩,Z3633⟩⟩,⟨⟨⟨Z183,(R (R Z4750 u12 12) u76 76),Z183,Z183⟩,⟨(R u24 Z1213 24),(R (R Z5548 u60 60) u124 124),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2152,Z6644,Z2152,Z2152⟩,Z2846⟩,⟨⟨Z347,(R (R Z4935 u12 12) u76 76),Z347,Z347⟩,⟨(R Z1408 u83 83),(R Z6000 u104 104),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u109 Z2318 109),Z6864,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z564,(R (R Z5010 u12 12) u76 76),Z564,Z564⟩,⟨(R u93 Z1580 93),Z6162,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z7317,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3382⟩,⟨⟨Z1005,Z5329,Z1005,Z1005⟩,⟨Z1860,(R (R Z6418 u83 83) u104 104),Z1860,Z1860⟩,⟨(R u113 Z2714 113),Z7714,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1029,(R (R Z5337 u60 60) u124 124),Z1029,Z1029⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6428 u83 83),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2743,(R Z7742 u104 104),Z2743,Z2743⟩⟩,⟨⟨(R Z191 u76 76),Z4790,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1218 24),(R (R Z5556 u60 60) u124 124),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2170,Z6658,Z2170,Z2170⟩,(R u24 Z2856 24)⟩,⟨⟨(R u24 Z359 24),(R (R Z4941 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1413,Z6010,Z1413,Z1413⟩,⟨(R u109 Z2323 109),(R Z6873 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3158⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z5016 u12 12) u76 76),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1591 93),(R Z6182 u83 83),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),(R Z7387 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1967,Z6512,Z1967,Z1967⟩,⟨Z2773,(R Z7806 u104 104),Z2773,Z2773⟩⟩,⟨⟨Z263,Z4820,Z263,Z263⟩,⟨(R u93 Z1292 93),(R (R Z5695 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,Z6694,Z2189,Z2189⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z434 65),(R (R Z4961 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z6050 u83 83),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2357 109),(R Z7011 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3259⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),(R (R Z5041 u12 12) u76 76),(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R Z1736 u33 33),Z6240,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2556 113),(R Z7523 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1144 u88 88),(R (R Z5428 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2042,Z6556,Z2042,Z2042⟩,⟨Z2802,Z7844,Z2802,Z2802⟩⟩,⟨⟨(R Z298 u78 78),Z4869,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1342,(R (R Z5811 u60 60) u124 124),Z1342,Z1342⟩,⟨(R u99 Z2232 99),(R Z6798 u104 104),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z2991⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4978 u12 12) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1499 93),Z6090,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7094 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R Z3313 u124 124)⟩,⟨⟨(R Z930 u81 81),Z5194,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6288,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7554,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3586⟩⟩,⟨⟨⟨Z160,(R (R Z4737 u12 12) u76 76),Z160,Z160⟩,⟨(R Z1200 u83 83),Z5508,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u109 Z2110 109),(R Z6620 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2828⟩,⟨⟨(R u103 Z333 103),(R (R Z4923 u12 12) u76 76),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1364,Z5966,Z1364,Z1364⟩,⟨(R (R Z2292 u76 76) u124 124),Z6841,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3042⟩,⟨⟨Z551,(R (R Z4998 u12 12) u76 76),Z551,Z551⟩,⟨(R u93 Z1535 93),(R Z6140 u104 104),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),(R Z7240 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3339⟩,⟨⟨(R u24 Z994 24),Z5315,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1836,Z6386,Z1836,Z1836⟩,⟨Z2673,(R (R Z7622 u64 64) u83 83),Z2673,Z2673⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3765,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z1036 u83 83) u88 88),Z5345,(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6436 u83 83),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2751,Z7749,Z2751,Z2751⟩⟩,⟨⟨(R u1 Z195 1),Z4799,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1222 24),Z5577,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2176,(R Z6670 u64 64),Z2176,Z2176⟩,Z2871⟩,⟨⟨(R u24 Z369 24),(R (R Z4948 u12 12) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R Z1437 u12 12) u60 60),Z6018,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2328 109),(R Z6900 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3196⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5020 u12 12) u76 76),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1595 93),(R Z6202 u104 104),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2528 49),(R Z7397 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1107 24),Z5386,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1972 u104 104),Z6524,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2777,(R (R Z7811 u64 64) u104 104),Z2777,Z2777⟩⟩,⟨⟨Z270,Z4837,Z270,Z270⟩,⟨Z1307,(R (R Z5747 u60 60) u124 124),Z1307,Z1307⟩,⟨(R Z2210 u35 35),(R Z6708 u64 64),(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u65 Z447 65),(R (R Z4965 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1487 93),Z6062,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2363 109),Z7029,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3292⟩,⟨⟨Z883,(R (R Z5046 u12 12) u76 76),Z883,Z883⟩,⟨Z1751,Z6254,Z1751,Z1751⟩,⟨Z2575,Z7529,Z2575,Z2575⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1148,Z5441,Z1148,Z1148⟩,⟨Z2047,Z6564,Z2047,Z2047⟩,(R Z2812 u39 39)⟩,⟨⟨Z314,(R (R Z4886 u60 60) u124 124),Z314,Z314⟩,⟨Z1347,Z5852,Z1347,Z1347⟩,⟨Z2242,(R Z6805 u64 64),Z2242,Z2242⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z510 u78 78),(R (R Z4985 u12 12) u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z6100 u64 64),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7126,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3318⟩,⟨⟨Z941,Z5220,Z941,Z941⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z6352 u83 83),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2647,(R (R Z7580 u83 83) u104 104),Z2647,Z2647⟩,Z3613⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4741 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u24 Z1205 24),(R (R Z5529 u60 60) u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2122 109),(R (R Z6628 u64 64) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u103 Z2832 103)⟩,⟨⟨Z340,(R (R Z4927 u12 12) u76 76),Z340,Z340⟩,⟨Z1380,(R Z5978 u83 83),Z1380,Z1380⟩,⟨(R u45 Z2303 45),(R Z6856 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3046 u124 124)⟩,⟨⟨Z557,(R (R Z5002 u12 12) u76 76),Z557,Z557⟩,⟨(R u29 Z1556 29),Z6148,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2496 49),Z7285,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3353⟩,⟨⟨Z998,Z5320,Z998,Z998⟩,⟨(R u99 Z1847 99),Z6396,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2678 u124 124),Z7691,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1040 u83 83) u88 88),(R (R Z5360 u60 60) u124 124),(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨Z1934,(R (R Z6446 u64 64) u83 83),Z1934,Z1934⟩,⟨Z2762,Z7761,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z226 65),Z4806,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1226 24),Z5621,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2180,Z6678,Z2180,Z2180⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u80 Z381 80),(R (R Z4952 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1441,(R Z6026 u64 64),Z1441,Z1441⟩,⟨(R u45 Z2332 45),Z6952,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3208⟩,⟨⟨(R u80 Z755 80),(R (R Z5025 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1642 80),Z6214,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2532 49),(R Z7494 u83 83),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3843,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1120,(R (R Z5409 u60 60) u124 124),Z1120,Z1120⟩,⟨(R Z1976 u104 104),(R Z6540 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2781,Z7819,Z2781,Z2781⟩⟩,⟨⟨Z285,Z4849,Z285,Z285⟩,⟨Z1317,Z5760,Z1317,Z1317⟩,⟨Z2219,(R Z6723 u104 104),Z2219,Z2219⟩,(R Z2969 u60 60)⟩,⟨⟨(R u14 Z465 14),(R (R Z4969 u12 12) u76 76),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1491 93),Z6074,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2385 45),(R Z7082 u83 83),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3299⟩,⟨⟨Z920,(R (R Z5050 u12 12) u76 76),Z920,Z920⟩,⟨Z1756,Z6268,Z1756,Z1756⟩,⟨(R u49 Z2586 49),(R Z7542 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3880,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1158 24),Z5466,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2051 u39 39),(R Z6604 u104 104),(R Z2051 u39 39),(R Z2051 u39 39)⟩,Z2817⟩,⟨⟨(R Z323 u39 39),(R (R Z4895 u60 60) u124 124),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1354,Z5871,Z1354,Z1354⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z6812 u83 83),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,Z2999⟩,⟨⟨Z525,(R (R Z4989 u12 12) u76 76),Z525,Z525⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6116,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7147 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3323⟩,⟨⟨(R Z958 u17 17),(R (R Z5274 u60 60) u124 124),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1818,(R Z6370 u104 104),Z1818,Z1818⟩,⟨(R Z2652 u60 60),(R (R Z7587 u64 64) u83 83),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3619⟩⟩,⟨⟨⟨Z177,(R (R Z4747 u12 12) u76 76),Z177,Z177⟩,⟨(R u24 Z1209 24),Z5542,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2146,Z6636,Z2146,Z2146⟩,Z2841⟩,⟨⟨(R u103 Z344 103),(R (R Z4932 u12 12) u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1396,Z5990,Z1396,Z1396⟩,⟨(R u109 Z2315 109),(R Z6861 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3050 u124 124)⟩,⟨⟨(R Z561 u76 76),(R (R Z5007 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1567 29),Z6156,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),(R Z7312 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3372⟩,⟨⟨(R u24 Z1002 24),Z5326,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u99 Z1854 99),(R Z6408 u83 83),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u49 Z2693 49),(R (R Z7711 u64 64) u104 104),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨Z35,Z3797,Z35,Z35⟩,⟨(R u93 Z1070 93),Z5372,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,(R Z6502 u104 104),Z1943,Z1943⟩,⟨Z2769,(R Z7800 u104 104),Z2769,Z2769⟩⟩,⟨⟨Z247,Z4815,Z247,Z247⟩,⟨(R Z1278 u17 17),(R (R Z5651 u60 60) u124 124),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2185,Z6684,Z2185,Z2185⟩,Z2893⟩,⟨⟨Z406,(R (R Z4956 u12 12) u76 76),Z406,Z406⟩,⟨(R (R Z1463 u76 76) u124 124),Z6036,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2337 45),(R Z6991 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 Z812 80),(R (R Z5036 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1712,Z6224,Z1712,Z1712⟩,⟨(R u113 Z2552 113),(R (R Z7500 u64 64) u83 83),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1139,Z5420,Z1139,Z1139⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6548,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2785,(R Z7832 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R Z294 u78 78),Z4859,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1327,Z5798,Z1327,Z1327⟩,⟨(R u99 Z2224 99),Z6741,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z2979⟩,⟨⟨(R u14 Z478 14),(R (R Z4974 u12 12) u76 76),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1495 93),Z6082,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2398 45),Z7089,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3306⟩,⟨⟨Z924,(R (R (R (R Z5054 u12 12) u60 60) u76 76) u124 124),Z924,Z924⟩,⟨(R Z1761 u97 97),Z6276,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2603 113),Z7546,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3886,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1196 u83 83) u88 88),(R (R Z5478 u60 60) u124 124),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨Z2056,(R Z6612 u104 104),Z2056,Z2056⟩,(R u103 Z2821 103)⟩,⟨⟨Z329,(R (R Z4902 u60 60) u124 124),Z329,Z329⟩,⟨Z1358,Z5956,Z1358,Z1358⟩,⟨Z2270,Z6832,Z2270,Z2270⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z534 u12 12),(R (R Z4993 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1528 93),Z6128,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2471 80),Z7165,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3328⟩,⟨⟨Z989,(R (R Z5310 u60 60) u124 124),Z989,Z989⟩,⟨Z1832,Z6378,Z1832,Z1832⟩,⟨Z2661,(R (R (R Z7611 u64 64) u83 83) u104 104),Z2661,Z2661⟩,Z3635⟩⟩,⟨⟨⟨Z186,Z4775,Z186,Z186⟩,⟨(R u24 Z1214 24),Z5549,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2156,Z6648,Z2156,Z2156⟩,(R u24 Z2847 24)⟩,⟨⟨Z353,(R (R Z4936 u12 12) u76 76),Z353,Z353⟩,⟨Z1409,Z6002,Z1409,Z1409⟩,⟨(R u109 Z2319 109),(R Z6868 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5011 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1581 93),Z6164,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),(R Z7361 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3384⟩,⟨⟨(R u24 Z1006 24),Z5330,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1864,(R (R Z6420 u83 83) u104 104),Z1864,Z1864⟩,⟨(R u113 Z2720 113),(R Z7717 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1030,Z5339,Z1030,Z1030⟩,⟨(R u109 Z1905 109),(R Z6430 u83 83),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2748,(R Z7746 u104 104),Z2748,Z2748⟩⟩,⟨⟨(R Z192 u76 76),Z4792,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u24 Z1219 24),Z5568,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2171,Z6660,Z2171,Z2171⟩,(R u24 Z2859 24)⟩,⟨⟨Z360,(R (R Z4942 u12 12) u76 76),Z360,Z360⟩,⟨Z1414,Z6012,Z1414,Z1414⟩,⟨(R u109 Z2324 109),Z6876,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z5017 u12 12) u76 76),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1592 93),(R Z6184 u83 83),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),Z7390,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1091 u81 81),Z5380,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1968,Z6514,Z1968,Z1968⟩,⟨Z2774,(R (R Z7807 u64 64) u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u14 Z264 14),Z4824,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1293 93),(R (R Z5699 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2192,Z6696,Z2192,Z2192⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z440 65),(R (R Z4962 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1484 93),(R Z6052 u83 83),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),(R (R Z7015 u64 64) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3260⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z5043 u12 12) u76 76),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1737 u33 33),(R Z6242 u83 83),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2557 113),Z7524,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3498⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,⟨(R Z1145 u88 88),Z5429,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2044,Z6558,Z2044,Z2044⟩,⟨Z2805,Z7846,Z2805,Z2805⟩⟩,⟨⟨(R Z299 u78 78),Z4872,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1343,(R (R Z5814 u60 60) u124 124),Z1343,Z1343⟩,⟨(R u99 Z2233 99),Z6799,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z2992⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4979 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1500,Z6092,Z1500,Z1500⟩,⟨(R u109 Z2420 109),(R (R Z7099 u83 83) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3315 u124 124)⟩,⟨⟨(R Z932 u81 81),(R (R Z5205 u60 60) u124 124),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z6290 u64 64),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2628,Z7555,Z2628,Z2628⟩,Z3589⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4738 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u24 Z1202 24),(R (R Z5518 u60 60) u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2115 109),(R Z6622 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u103 Z2829 103)⟩,⟨⟨Z334,(R (R Z4924 u12 12) u76 76),Z334,Z334⟩,⟨Z1368,Z5968,Z1368,Z1368⟩,⟨(R (R Z2293 u76 76) u124 124),Z6842,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3043⟩,⟨⟨Z554,(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124),Z554,Z554⟩,⟨Z1553,Z6142,Z1553,Z1553⟩,⟨(R u49 Z2491 49),(R Z7265 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3341⟩,⟨⟨(R u24 Z995 24),Z5316,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1837,Z6388,Z1837,Z1837⟩,⟨(R Z2675 u124 124),(R Z7625 u83 83),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1037 u83 83) u88 88),(R (R Z5349 u60 60) u124 124),(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨(R u109 Z1917 109),(R Z6438 u83 83),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2752,(R Z7753 u64 64),Z2752,Z2752⟩⟩,⟨⟨(R u1 Z206 1),Z4802,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1223 24),(R (R Z5581 u60 60) u124 124),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2177,(R Z6672 u64 64),Z2177,Z2177⟩,Z2877⟩,⟨⟨(R u24 Z372 24),(R (R (R (R Z4949 u12 12) u60 60) u76 76) u124 124),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R Z1438 u12 12) u60 60),Z6020,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2329,(R Z6946 u83 83),Z2329,Z2329⟩,Z3205⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5022 u12 12) u76 76),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1606,(R Z6204 u104 104),Z1606,Z1606⟩,⟨(R u49 Z2529 49),(R Z7490 u83 83),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1108 24),(R (R Z5400 u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1973 u104 104),Z6528,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2778,(R (R Z7814 u64 64) u104 104),Z2778,Z2778⟩⟩,⟨⟨Z276,Z4840,Z276,Z276⟩,⟨Z1309,Z5754,Z1309,Z1309⟩,⟨(R Z2211 u35 35),(R Z6710 u64 64),(R Z2211 u35 35),(R Z2211 u35 35)⟩,Z2942⟩,⟨⟨(R u65 Z452 65),(R (R Z4966 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1488 93),Z6064,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2381 u78 78),(R Z7033 u64 64),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3293⟩,⟨⟨(R Z904 u17 17),(R (R Z5047 u12 12) u76 76),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1752,Z6256,Z1752,Z1752⟩,⟨(R u49 Z2576 49),(R Z7539 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1152 24),(R (R Z5451 u60 60) u124 124),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2048,(R Z6566 u64 64),Z2048,Z2048⟩,(R Z2813 u39 39)⟩,⟨⟨Z317,Z4888,Z317,Z317⟩,⟨Z1348,(R (R Z5860 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2243,(R Z6807 u83 83),Z2243,Z2243⟩,(R Z2996 u124 124)⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4986 u12 12) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1504 29),Z6106,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2424 109),(R Z7127 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3319⟩,⟨⟨Z944,Z5225,Z944,Z944⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6360,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R Z2649 u60 60),(R Z7581 u83 83),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3614⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4742 u12 12) u76 76),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u24 Z1206 24),Z5530,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2128 109),Z6630,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u103 Z2833 103)⟩,⟨⟨(R u103 Z341 103),(R (R Z4928 u12 12) u76 76),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1390,(R Z5980 u83 83),Z1390,Z1390⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6857 u104 104),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R Z3047 u124 124)⟩,⟨⟨Z558,(R (R Z5003 u12 12) u76 76),Z558,Z558⟩,⟨(R u29 Z1557 29),Z6150,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2499 49),(R Z7291 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3355⟩,⟨⟨Z999,Z5321,Z999,Z999⟩,⟨(R u99 Z1848 99),(R Z6398 u64 64),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2679 u124 124),(R Z7696 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1041 u88 88),Z5363,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1936,(R (R Z6448 u64 64) u83 83),Z1936,Z1936⟩,⟨Z2763,(R Z7797 u104 104),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4810 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1227 24),Z5623,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2182,Z6680,Z2182,Z2182⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨(R u80 Z384 80),(R (R Z4953 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1444,(R Z6028 u64 64),Z1444,Z1444⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6953,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3209⟩,⟨⟨(R u80 Z757 80),(R (R (R (R Z5026 u12 12) u60 60) u76 76) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1648 80),Z6216,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2549 113),(R Z7495 u83 83),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1127,(R (R Z5412 u60 60) u124 124),Z1127,Z1127⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6542,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2782,(R Z7822 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z286,Z4852,Z286,Z286⟩,⟨Z1321,(R (R Z5771 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u99 Z2220 99),Z6724,(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u14 Z466 14),(R (R Z4970 u12 12) u76 76),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1492 93),Z6076,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2386 45),Z7085,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3300⟩,⟨⟨Z921,(R (R (R (R Z5051 u12 12) u60 60) u76 76) u124 124),Z921,Z921⟩,⟨Z1758,Z6270,Z1758,Z1758⟩,⟨(R u49 Z2588 49),(R Z7543 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1164,Z5469,Z1164,Z1164⟩,⟨(R Z2053 u39 39),(R Z6606 u104 104),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2818⟩,⟨⟨(R Z324 u39 39),(R (R Z4898 u60 60) u124 124),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1355,Z5879,Z1355,Z1355⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z6817 u64 64) u83 83),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3011⟩,⟨⟨Z530,(R (R Z4990 u12 12) u76 76),Z530,Z530⟩,⟨(R u29 Z1509 29),(R Z6118 u83 83),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7148 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3325⟩,⟨⟨(R Z959 u17 17),(R (R Z5282 u60 60) u124 124),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1829,(R Z6372 u104 104),Z1829,Z1829⟩,⟨(R Z2653 u60 60),(R (R Z7605 u83 83) u104 104),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3620⟩⟩,⟨⟨⟨Z179,(R (R (R (R Z4748 u12 12) u60 60) u76 76) u124 124),Z179,Z179⟩,⟨(R u24 Z1210 24),Z5544,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2150,Z6638,Z2150,Z2150⟩,Z2843⟩,⟨⟨(R u103 Z345 103),(R (R Z4933 u12 12) u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1402,Z5992,Z1402,Z1402⟩,⟨(R u109 Z2316 109),(R (R Z6862 u64 64) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3051⟩,⟨⟨(R Z562 u76 76),(R (R Z5008 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1568 29),Z6158,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),Z7314,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3373⟩,⟨⟨Z1003,Z5327,Z1003,Z1003⟩,⟨Z1858,(R Z6410 u83 83),Z1858,Z1858⟩,⟨(R u113 Z2708 113),Z7712,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),Z5373,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1948,(R Z6504 u104 104),Z1948,Z1948⟩,⟨Z2770,(R (R Z7802 u64 64) u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u14 Z256 14),Z4816,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1281 93),Z5652,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2186,(R Z6688 u64 64),Z2186,Z2186⟩,(R u49 Z2895 49)⟩,⟨⟨(R u1 Z408 1),(R (R Z4957 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1464 u76 76) u124 124),Z6038,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6994,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3242⟩,⟨⟨(R u80 Z813 80),(R (R Z5038 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1733 u33 33),(R Z6230 u64 64),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2553 113),(R Z7514 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3855,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,Z5421,Z1140,Z1140⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6550,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2786,Z7833,Z2786,Z2786⟩⟩,⟨⟨(R Z295 u78 78),Z4864,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1335,(R (R Z5799 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2225,(R Z6747 u64 64),Z2225,Z2225⟩,Z2982⟩,⟨⟨(R Z483 u12 12),(R (R Z4975 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1496 93),Z6084,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),Z7091,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3310⟩,⟨⟨Z926,(R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124),Z926,Z926⟩,⟨(R Z1762 u97 97),Z6278,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z7551 u64 64),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4734 u12 12) u76 76),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R (R Z1197 u83 83) u88 88),Z5479,(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨Z2083,(R Z6614 u104 104),Z2083,Z2083⟩,Z2822⟩,⟨⟨(R u103 Z330 103),Z4903,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1359,Z5958,Z1359,Z1359⟩,⟨Z2273,Z6833,Z2273,Z2273⟩,Z3037⟩,⟨⟨(R Z536 u12 12),(R (R Z4995 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1530 93),Z6130,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2474 80),(R Z7202 u83 83),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3331⟩,⟨⟨(R u24 Z990 24),(R (R Z5311 u60 60) u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1833,Z6380,Z1833,Z1833⟩,⟨Z2664,(R Z7612 u83 83),Z2664,Z2664⟩,Z3637⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4784,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1215 24),Z5550,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2164,(R Z6652 u64 64),Z2164,Z2164⟩,(R u24 Z2850 24)⟩,⟨⟨Z354,(R (R Z4937 u12 12) u76 76),Z354,Z354⟩,⟨(R Z1410 u83 83),Z6004,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u109 Z2320 109),Z6869,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5012 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1582 93),(R Z6168 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7370 u104 104),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3385⟩,⟨⟨(R u24 Z1007 24),Z5331,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1870 u104 104),(R Z6422 u83 83),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2731,(R Z7722 u64 64),Z2731,Z2731⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1031,Z5340,Z1031,Z1031⟩,⟨(R u109 Z1906 109),(R Z6432 u83 83),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2749,(R (R Z7747 u64 64) u104 104),Z2749,Z2749⟩⟩,⟨⟨(R Z193 u76 76),Z4795,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u24 Z1220 24),(R (R Z5574 u60 60) u124 124),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2174,Z6664,Z2174,Z2174⟩,Z2867⟩,⟨⟨(R u24 Z363 24),(R (R Z4943 u12 12) u76 76),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1418,Z6014,Z1418,Z1418⟩,⟨(R u109 Z2325 109),Z6887,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R (R (R Z5018 u12 12) u60 60) u76 76) u124 124),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1593 93),Z6192,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),(R Z7394 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z5381,Z1095,Z1095⟩,⟨Z1969,Z6516,Z1969,Z1969⟩,⟨Z2775,(R Z7808 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u14 Z265 14),Z4827,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1299 93),(R (R Z5714 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2199,(R Z6700 u64 64),Z2199,Z2199⟩,(R u113 Z2933 113)⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1485 93),Z6058,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),Z7017,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3261⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1749,(R Z6244 u83 83),Z1749,Z1749⟩,⟨(R u113 Z2558 113),Z7525,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3500⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z1146,Z5434,Z1146,Z1146⟩,⟨Z2045,Z6560,Z2045,Z2045⟩,⟨(R Z2810 u39 39),(R Z7848 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z300,(R (R Z4873 u60 60) u124 124),Z300,Z300⟩,⟨Z1344,(R (R Z5850 u60 60) u124 124),Z1344,Z1344⟩,⟨(R u99 Z2235 99),Z6800,(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R Z2993 u124 124)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4980 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1501 29),Z6094,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),(R (R Z7106 u64 64) u83 83),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z3316 u124 124)⟩,⟨⟨(R Z933 u81 81),Z5207,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u99 Z1799 99),(R Z6292 u64 64),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2640,(R Z7556 u64 64),Z2640,Z2640⟩,Z3591⟩⟩,⟨⟨⟨Z164,(R (R Z4739 u12 12) u76 76),Z164,Z164⟩,⟨(R u24 Z1203 24),Z5522,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2116 109),(R Z6624 u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u103 Z2830 103)⟩,⟨⟨(R u103 Z335 103),(R (R Z4925 u12 12) u76 76),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1369,Z5974,Z1369,Z1369⟩,⟨(R (R Z2294 u76 76) u124 124),Z6846,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3044⟩,⟨⟨Z555,(R (R Z5000 u12 12) u76 76),Z555,Z555⟩,⟨(R u29 Z1554 29),Z6144,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2492 49),(R (R Z7271 u64 64) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3351⟩,⟨⟨(R u24 Z996 24),Z5317,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1838,Z6392,Z1838,Z1838⟩,⟨(R Z2676 u124 124),(R Z7689 u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3769,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1038 u83 83) u88 88),Z5353,(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨Z1924,(R Z6440 u83 83),Z1924,Z1924⟩,⟨Z2754,Z7757,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z207 1),Z4803,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1224 24),(R (R Z5585 u60 60) u124 124),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2178,Z6674,Z2178,Z2178⟩,(R Z2887 u104 104)⟩,⟨⟨(R Z375 u16 16),(R (R Z4950 u12 12) u76 76),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1439 u12 12) u60 60),Z6022,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u45 Z2330 45),Z6949,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3206⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5023 u12 12) u76 76),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u24 Z1611 24),Z6210,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2530 49),(R Z7491 u83 83),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1111 24),Z5401,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1974 u104 104),(R Z6532 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2779,(R (R Z7817 u64 64) u104 104),Z2779,Z2779⟩⟩,⟨⟨Z277,Z4842,Z277,Z277⟩,⟨Z1310,Z5757,Z1310,Z1310⟩,⟨(R u99 Z2217 99),(R Z6712 u64 64),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z2946⟩,⟨⟨Z455,(R (R Z4967 u12 12) u76 76),Z455,Z455⟩,⟨(R u93 Z1489 93),(R Z6070 u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,Z7039,Z2382,Z2382⟩,Z3294⟩,⟨⟨(R Z906 u17 17),(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1753,(R Z6262 u104 104),Z1753,Z1753⟩,⟨(R u49 Z2577 49),(R Z7540 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3878,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1154 24),Z5453,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2049,(R Z6568 u64 64),Z2049,Z2049⟩,Z2815⟩,⟨⟨Z321,Z4890,Z321,Z321⟩,⟨Z1349,Z5865,Z1349,Z1349⟩,⟨Z2247,(R (R Z6810 u83 83) u104 104),Z2247,Z2247⟩,Z2997⟩,⟨⟨Z512,(R (R Z4987 u12 12) u76 76),Z512,Z512⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6108,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2435,(R Z7145 u104 104),Z2435,Z2435⟩,Z3320⟩,⟨⟨Z953,(R (R Z5232 u60 60) u124 124),Z953,Z953⟩,⟨(R u103 (R u99 Z1810 99) 103),Z6362,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R Z2650 u60 60),(R Z7582 u83 83),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3615⟩⟩,⟨⟨⟨Z173,(R (R Z4744 u12 12) u76 76),Z173,Z173⟩,⟨(R u24 Z1207 24),Z5532,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z2133 u97 97),Z6632,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2835⟩,⟨⟨(R u103 Z342 103),(R (R Z4930 u12 12) u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1392,Z5986,Z1392,Z1392⟩,⟨(R u109 Z2313 109),(R Z6858 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3048 u124 124)⟩,⟨⟨(R Z559 u76 76),(R (R Z5005 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1565 29),Z6152,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7307 u83 83),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3357⟩,⟨⟨(R u24 Z1000 24),Z5323,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u99 Z1852 99),(R Z6400 u64 64),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R Z2680 u124 124),(R Z7705 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1042,Z5369,Z1042,Z1042⟩,⟨Z1937,Z6494,Z1937,Z1937⟩,⟨Z2764,(R Z7798 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z232 65),Z4811,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,(R (R Z5635 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2183,Z6682,Z2183,Z2183⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨(R u80 Z390 80),(R (R Z4954 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1450,Z6030,Z1450,Z1450⟩,⟨(R u45 Z2335 45),Z6955,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3211⟩,⟨⟨Z776,(R (R Z5027 u12 12) u76 76),Z776,Z776⟩,⟨(R u80 Z1651 80),Z6218,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2550 113),(R Z7497 u83 83),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,(R (R Z5415 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6544,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2783,Z7825,Z2783,Z2783⟩⟩,⟨⟨Z289,Z4855,Z289,Z289⟩,⟨Z1322,(R (R Z5783 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2222,(R Z6730 u64 64),Z2222,Z2222⟩,(R Z2972 u60 60)⟩,⟨⟨(R u14 Z476 14),(R (R Z4972 u12 12) u76 76),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1493 93),Z6078,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),(R Z7087 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3304⟩,⟨⟨Z922,(R (R Z5052 u12 12) u76 76),Z922,Z922⟩,⟨(R Z1759 u97 97),Z6272,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2590 49),(R Z7544 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,(R (R Z5470 u60 60) u124 124),Z1167,Z1167⟩,⟨(R Z2054 u39 39),(R Z6608 u104 104),(R Z2054 u39 39),(R Z2054 u39 39)⟩,(R u103 Z2819 103)⟩,⟨⟨(R Z325 u39 39),Z4899,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1356,Z5935,Z1356,Z1356⟩,⟨(R (R Z2268 u12 12) u60 60),Z6829,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3016⟩,⟨⟨Z531,(R (R Z4991 u12 12) u76 76),Z531,Z531⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z6120 u83 83),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7151 u64 64) u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3326⟩,⟨⟨(R Z960 u17 17),Z5302,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1830,Z6374,Z1830,Z1830⟩,⟨(R Z2654 u60 60),(R (R Z7606 u83 83) u104 104),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3632⟩⟩,⟨⟨⟨Z180,(R (R Z4749 u12 12) u76 76),Z180,Z180⟩,⟨(R u24 Z1211 24),Z5547,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2151,Z6640,Z2151,Z2151⟩,(R u24 Z2844 24)⟩,⟨⟨(R u103 Z346 103),(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1407 u83 83),(R Z5998 u104 104),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u109 Z2317 109),Z6863,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z563 u76 76),(R (R (R (R Z5009 u12 12) u60 60) u76 76) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1569 29),Z6160,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2511 113),Z7316,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3375⟩,⟨⟨Z1004,Z5328,Z1004,Z1004⟩,⟨Z1859,(R Z6412 u83 83),Z1859,Z1859⟩,⟨(R u113 Z2713 113),Z7713,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),Z5376,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1956,Z6508,Z1956,Z1956⟩,⟨Z2771,(R Z7803 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u14 Z261 14),Z4817,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1286 93),Z5666,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2187,Z6690,Z2187,Z2187⟩,(R u49 Z2901 49)⟩,⟨⟨(R u1 Z414 1),(R (R Z4959 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1465 u76 76) u124 124),Z6046,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7009 u104 104),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3244⟩,⟨⟨(R u80 Z823 80),(R (R (R (R Z5039 u12 12) u60 60) u76 76) u124 124),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R Z1734 u33 33),(R Z6232 u64 64),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2554 113),Z7516,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3857,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1142 u88 88),Z5422,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6552,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2787,Z7835,Z2787,Z2787⟩⟩,⟨⟨Z296,(R (R Z4865 u60 60) u124 124),Z296,Z296⟩,⟨Z1336,Z5800,Z1336,Z1336⟩,⟨(R u99 Z2229 99),Z6765,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z2989⟩,⟨⟨Z495,(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124),Z495,Z495⟩,⟨(R u93 Z1497 93),Z6086,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7092,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R Z3311 u124 124)⟩,⟨⟨Z927,(R (R Z5056 u12 12) u76 76),Z927,Z927⟩,⟨(R Z1763 u97 97),Z6280,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2612 113),Z7552,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4735 u12 12) u76 76),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z1198 u88 88),Z5493,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2084 45),(R Z6616 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u103 Z2823 103)⟩,⟨⟨Z331,(R (R Z4921 u12 12) u76 76),Z331,Z331⟩,⟨Z1360,Z5960,Z1360,Z1360⟩,⟨Z2279,(R Z6838 u64 64),Z2279,Z2279⟩,Z3038⟩,⟨⟨(R Z537 u12 12),(R (R Z4996 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1531 93),Z6132,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2480 80),(R Z7207 u104 104),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3333⟩,⟨⟨Z992,Z5313,Z992,Z992⟩,⟨Z1834,Z6382,Z1834,Z1834⟩,⟨Z2666,(R Z7614 u83 83),Z2666,Z2666⟩,Z3639⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4788,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 Z1216 24),Z5552,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2165,Z6654,Z2165,Z2165⟩,Z2852⟩,⟨⟨(R u24 Z356 24),(R (R Z4938 u12 12) u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1411 u83 83),Z6006,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u109 Z2321 109),Z6870,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5014 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1583 93),Z6178,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,(R (R Z7376 u64 64) u104 104),Z2522,Z2522⟩,Z3388⟩,⟨⟨(R u24 Z1008 24),Z5334,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1871,(R Z6424 u83 83),Z1871,Z1871⟩,⟨Z2734,Z7725,Z2734,Z2734⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33682 ok33682)
