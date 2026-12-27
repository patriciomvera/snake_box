import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s35212 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 57349) (lf 57349)) (node (lf 303139) (lf 963886874261880899) (lf 303139) (lf 303139)) (node (lf 565315) (lf 8264961099116549947444) (lf 565315) (lf 565315)) (node (lf 140752589652176) (lf 882782497342226444) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 9740061023700435124228) (lf 3359063) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7046897705) (lf 7822338300747308433424) (lf 7046897705) (lf 7046897705)) (node (lf 8560226109437932765320) (lf 1130512367248523272) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047028777) (lf 140747554947094) (lf 7047028777) (lf 7047028777))) (node (node (lf 7527046286980775231620) (lf 810727102260609040) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664227982) (lf 6715389547731715719196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395921) (lf 1130511269750145062) (lf 53331750395921) (lf 53331750395921)) (node (lf 1657385143260479568) (lf 8707745998485074772004) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 117110136316053) (lf 900827139535339566) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968320663) (lf 9298059825442386935848) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 140754334613612) (lf 761931) (lf 761931)) (node (lf 140753999134952) (lf 114362363281476) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1597579) (lf 3260709) (lf 1597579) (lf 1597579)) (node (lf 99517145063557) (lf 810731505474502672) (lf 99517145063557) (lf 99517145063557)) (node (lf 112713432342661) (lf 9371954894725486215220) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 8707800028486463782924) (lf 1925283) (lf 1925283))) (node (node (lf 92919001391241) (lf 3490145) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118005452542083208) (lf 774711505085366312) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551661581) (lf 1130538755796418572) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 828753594659684384) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140973581) (lf 89620667891740) (lf 1140973581) (lf 1140973581)) (node (lf 12148170899) (lf 7896026204447548293148) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 1130534360702631992) (lf 5839167571) (lf 5839167571)) (node (lf 13724904574675183108148) (lf 1153052357497307172) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615582834835) (lf 918834384642531382) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107875993) (lf 9371756731943835041836) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810525) (lf 891787497707929608) (lf 1810525) (lf 1810525)) (node (lf 14020088513050138345532) (lf 114362497499206) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10000343173) (lf 3211577) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 9371702673355143708688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 117661166649416) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 7674593210272011567118) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 7315234829) (lf 12080840756) (lf 7315234829) (lf 7315234829)) (node (lf 8707854109071898132676) (lf 1130517865612050452) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598572) (lf 13288128544) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 936828446616682632) (lf 10469531676) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93091568025198314593337364) (lf 9371909845535072895004) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 1130531063107223622) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298262528114529304756) (lf 129753513033766) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 101715094462601) (lf 14228676692) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 9298113870836938735660) (lf 1564851) (lf 1564851)) (node (lf 16980353237) (lf 8707610875103090622472) (lf 16980353237) (lf 16980353237)) (node (lf 140204310388959) (lf 134154378182736) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 4764852231) (lf 3457353) (lf 4764852231) (lf 4764852231)) (node (lf 31338833174565) (lf 7822230214356251344912) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 138553498501216) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 140747420729364) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093899) (lf 3441021) (lf 112710479093899) (lf 112710479093899)) (node (lf 3154468903) (lf 963882480644571212) (lf 3154468903) (lf 3154468903)) (node (lf 12322920488879407022094) (lf 1007648) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 139654017663206) (lf 2097184) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 29139004465171) (lf 783720904101576748) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759956) (lf 7527082322370501181480) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672278) (lf 16846225512) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114783927) (lf 8560181064089500958776) (lf 17114783927) (lf 17114783927))) (node (node (lf 103914386137229) (lf 954873085252239432) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091061) (lf 123156980039726) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 130851011411976) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 134156257230956) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 1144030862041055299) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 117659824472116) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 140746883858444) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9740205152083120300036) (lf 3490135) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 92919941079177) (lf 9298113855443775946768) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 1130533257969762312) (lf 1663051) (lf 1663051)) (node (lf 128108608430249) (lf 1153030366324899862) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3154255887) (lf 900827137522073616) (lf 3154255887) (lf 3154255887)) (node (lf 385069) (lf 7895981168451274506268) (lf 385069) (lf 385069)) (node (lf 6510223377) (lf 1130531060959739942) (lf 6510223377) (lf 6510223377)) (node (lf 16443662515) (lf 8707755005684329529380) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283269) (lf 12080021539) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 9371864816135868874792) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608356753915930) (lf 630578716770140168) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140753999036600) (lf 127556503011396) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 1089541) (lf 3211559) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 954846693550620688) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289221) (lf 116560447045686) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 127552744914956) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6198790635083801870468) (lf 3195235) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154485291) (lf 918826693161484328) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939107644646129676) (lf 1130504671069667342) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501005) (lf 140748628738080) (lf 8389501005) (lf 8389501005))) (node (node (lf 18143082815497) (lf 98966986489908) (lf 18143082815497) (lf 18143082815497)) (node (lf 16308920467) (lf 112160655638556) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 1130517868833275972) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 8560118003799113007142) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14429659287) (lf 1008906378532118582) (lf 14429659287) (lf 14429659287)) (node (lf 12416622761) (lf 7896026213243641315372) (lf 12416622761) (lf 12416622761)) (node (lf 6510321693) (lf 140746615422984) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345131228) (lf 130855172161606) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 11074117765) (lf 11074117765)) (node (lf 127005875314855) (lf 7527046280379342618640) (lf 127005875314855) (lf 127005875314855)) (node (lf 963880284776317062) (lf 116561923440716) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443613413) (lf 108861181181966) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740957921293) (lf 3162487) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125901) (lf 12215058486) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 1130538756333289492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 13959299104) (lf 1957999) (lf 1957999))) (node (node (lf 114358941221000) (lf 918841536836894748) (lf 114358941221000) (lf 114358941221000)) (node (lf 134702322573477) (lf 6715389554328785485864) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653364932) (lf 1130538759688732742) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 65428660084791) (lf 17181229094) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 101165338640532) (lf 15033720928) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056371) (lf 9298167914032467279916) (lf 2056371) (lf 2056371)) (node (lf 16980353181) (lf 8560117987306438590472) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099197104318) (lf 1153049061915164752) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 9597689991) (lf 3457357) (lf 9597689991) (lf 9597689991)) (node (lf 2751782921) (lf 7527091316375616405520) (lf 2751782921) (lf 2751782921)) (node (lf 114912455614661) (lf 9371900864724097204300) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 9002758786880050085908) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787525) (lf 3359103) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449468967) (lf 1008923974476496982) (lf 7449468967) (lf 7449468967)) (node (lf 6510223437) (lf 138004682096672) (lf 6510223437) (lf 6510223437)) (node (lf 139654017630382) (lf 140753863868448) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10182981059645083369476) (lf 11543273516) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1499191) (lf 7896026211044618059816) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 15972917358) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310421687) (lf 127555697705016) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 120958896808084) (lf 1144024269602144328) (lf 120958896808084) (lf 120958896808084)) (node (lf 1135011022027194524) (lf 9371846805035894243374) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1585320401457348688) (lf 8707908112678497615880) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3514795) (lf 17181818990) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 1135030264486920288) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 7822338320538517733428) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 1153011673955860492) (lf 1876163) (lf 1876163))) (node (node (lf 92919001325703) (lf 3473755) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402121) (lf 756690509506084892) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772262603) (lf 1130493675819008012) (lf 15772262603) (lf 15772262603)) (node (lf 1049465172316979368) (lf 129752439291926) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731956871) (lf 954870333050617872) (lf 9731956871) (lf 9731956871)) (node (lf 3020234769) (lf 7379481341585722294300) (lf 3020234769) (lf 3020234769)) (node (lf 123709085524113) (lf 1130538757541249062) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224480056519836713138) (lf 130852890460196) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230218758660702340) (lf 918833285130903604) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772813353) (lf 95669054717996) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056413) (lf 639585916024897544) (lf 2056413) (lf 2056413)) (node (lf 1040507) (lf 135253084520516) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 4630585349) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 7822122127965194256400) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 139650191573046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 17181016076) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793767399558) (lf 3178857) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15772000427) (lf 918828892184739884) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871749) (lf 1130534357884059662) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 140749836845088) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2214731785) (lf 112160387203139) (lf 2214731785) (lf 2214731785)) (node (lf 64324987412501) (lf 138548935098396) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 1130533261996294212) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 1153029267886997542) (lf 16980549813) (lf 16980549813))) (node (node (lf 12282159251) (lf 13422362691) (lf 12282159251) (lf 12282159251)) (node (lf 516157) (lf 116559775957036) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 8560027915313891016712) (lf 8389369933) (lf 8389369933)) (node (lf 9335178535360133824700) (lf 9003056051943247773766) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (node (lf 127005875298439) (lf 6715398548333900709904) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 139651667968076) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 129751902421006) (lf 16443547813) (lf 16443547813))) (node (node (lf 80999653353768227677749252) (lf 3309943) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812884109) (lf 13423018056) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449747527) (lf 1130531059885998102) (lf 7449747527) (lf 7449747527)) (node (lf 1040495) (lf 1098992666072973344) (lf 1040495) (lf 1040495))) (node (node (lf 10134659219) (lf 810740302842593320) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 7895981175048344272936) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 1130531063778312272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798732086116386390102) (lf 1153051258119880742) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 237595) (lf 16912769148) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 7379517380278345973806) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 1153029265873731592) (lf 794719) (lf 794719)) (node (lf 17249067233) (lf 1153055658985029712) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 10134610055) (lf 3408207) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241161) (lf 112159850332176) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 9372081013107238862932) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 1153035863748902932) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049477) (lf 3473791) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218744414351) (lf 6346436651858344083484) (lf 96218744414351) (lf 96218744414351)) (node (lf 663625) (lf 1130504672546062372) (lf 663625) (lf 663625)) (node (lf 909421) (lf 8560036937906308562980) (lf 909421) (lf 909421))) (node (node (lf 99516339626131) (lf 954870334929666092) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 116559507521576) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 2097275) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896633) (lf 1153049060304551992) (lf 16577896633) (lf 16577896633))) (node (node (lf 14966513807) (lf 963882483530252364) (lf 14966513807) (lf 14966513807)) (node (lf 8523341871) (lf 9298113871936450363438) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401323032608) (lf 1153055654153191432) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3211529) (lf 1153052362329145452) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3211553) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 702645114417414160) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 8265096207105371308084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 107761535320076) (lf 1892547) (lf 1892547))) (node (node (lf 92918464454789) (lf 3375457) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521160329) (lf 954848893110747164) (lf 128105521160329) (lf 128105521160329)) (node (lf 42336231399437) (lf 16845471756) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 828752495148040224) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222791) (lf 1008913528579162128) (lf 11745222791) (lf 11745222791)) (node (lf 1369119578441187344) (lf 98966515908636) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 123159329734800) (lf 1130517868027969592) (lf 123159329734800) (lf 123159329734800)) (node (lf 68727329300533) (lf 8707908128071660404772) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 47832446984199) (lf 12215148598) (lf 47832446984199) (lf 47832446984199)) (node (lf 171527639564328) (lf 9371729710346070769708) (lf 171527639564328) (lf 171527639564328)) (node (lf 1728715) (lf 738665108095631368) (lf 1728715) (lf 1728715)) (node (lf 2056427) (lf 9003074065242245660740) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483200005) (lf 3424565) (lf 2483200005) (lf 2483200005)) (node (lf 30239724216359) (lf 92368640737296) (lf 30239724216359) (lf 30239724216359)) (node (lf 5839069255) (lf 9298113876334496874550) (lf 5839069255) (lf 5839069255)) (node (lf 7315693605) (lf 1153055654421626892) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624254603) (lf 3285391) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 1135001674298916908) (lf 1417261) (lf 1417261)) (node (lf 130306960662733) (lf 1130494775867523092) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127590573) (lf 1044942872669356064) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114908697059469) (lf 138548666662979) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864341) (lf 9298077833243826683932) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509879364) (lf 140754334285892) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664461525) (lf 8560226090190170095654) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14429905047) (lf 13691805772) (lf 14429905047) (lf 14429905047)) (node (lf 1564861) (lf 139649520484396) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 7231871349203642138632) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544365527102) (lf 1153055658313941062) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 2617319431) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 7822203192758487072784) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874311) (lf 139652204838996) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 1153052356020912142) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321394720907) (lf 3219847) (lf 86321394720907) (lf 86321394720907)) (node (lf 1062952877763674252) (lf 15033630816) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12322920488879407054918) (lf 137999849668640) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 8523735143) (lf 15838576672) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161207443) (lf 918826688060915747) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460757) (lf 7379481348182792060968) (lf 134702859460757) (lf 134702859460757)) (node (lf 47834326425623) (lf 1130537660848177232) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880279) (lf 107764488110136) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127537679366701088780) (lf 17046986878) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107757) (lf 109962840309806) (lf 8389107757) (lf 8389107757)) (node (lf 1040479) (lf 8560226073697495678984) (lf 1040479) (lf 1040479)) (node (lf 3260675) (lf 134155988795496) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355901063) (lf 3391829) (lf 13355901063) (lf 13355901063)) (node (lf 31338833158153) (lf 138548129792016) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595131529) (lf 1130493675550572552) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 9003083046053221351444) (lf 16577781927) (lf 16577781927))) (node (node (lf 6346382602072256233604) (lf 139651063988259) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 855780147877691534) (lf 7379454319987958022172) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 663569) (lf 1130537657895387172) (lf 663569) (lf 663569)) (node (lf 7315726417) (lf 101166076067876) (lf 7315726417) (lf 7315726417))) (node (node (lf 99516339658901) (lf 1144008871808360492) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107859607) (lf 139649252048936) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108003719927611542) (lf 1130537662458789992) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17248985321) (lf 108864805060676) (lf 17248985321) (lf 17248985321))) (node (node (lf 14899724430) (lf 1135019264605519939) (lf 14899724430) (lf 14899724430)) (node (lf 1564847) (lf 9371954891426951331886) (lf 1564847) (lf 1564847)) (node (lf 123709958095056) (lf 7305577262904345001996) (lf 123709958095056) (lf 123709958095056)) (lf 3195149))))) (node (node (node (node (node (lf 90117) (lf 3244303) (lf 90117) (lf 90117)) (node (lf 319523) (lf 1008922871206674499) (lf 319523) (lf 319523)) (node (lf 581699) (lf 109963242962996) (lf 581699) (lf 581699)) (node (lf 843877) (lf 936825693675978764) (lf 843877) (lf 843877))) (node (node (lf 79791760605864921497911300) (lf 3408215) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7046766601) (lf 8265060158517142978576) (lf 7046766601) (lf 7046766601)) (node (lf 1044945627757707400) (lf 1130517864806744072) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282128667113555558440) (lf 107762206408726) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7527046286980976582788) (lf 10939924496) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8781505959233624260750) (lf 94568469331996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448785) (lf 1130512369261789222) (lf 5436448785) (lf 5436448785)) (node (lf 7986913395) (lf 1153029267752779812) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626117) (lf 1008901980485607470) (lf 99516339626117) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 9371846801737359360040) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 1130537662861443182) (lf 761883) (lf 761883)) (node (lf 1153056760913526968) (lf 8707800059272789360708) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1335443) (lf 3309861) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 10201726992) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377215173) (lf 9372080995515052818484) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 8781587004781436207116) (lf 1990851) (lf 1990851))) (node (node (lf 110511187435657) (lf 3514795) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044936279962468488) (lf 783718704340123688) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827939109294114947140) (lf 140754333827084) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 936839987327189024) (lf 1941613) (lf 1941613))) (node (node (lf 1140973577) (lf 107212853936156) (lf 1140973577) (lf 1140973577)) (node (lf 16308936883) (lf 9297978754052024352796) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 1130537659237564472) (lf 14430150867) (lf 14430150867)) (node (lf 16980549875) (lf 7231952430489609371686) (lf 16980549875) (lf 16980549875))) (node (node (lf 118207768879251) (lf 954863182198366262) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639145) (lf 100067101294636) (lf 12416639145) (lf 12416639145)) (node (lf 6510321749) (lf 936823494652723208) (lf 6510321749) (lf 6510321749)) (node (lf 114852565098911132447113276) (lf 1153035867104346182) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074084997) (lf 3277113) (lf 11074084997) (lf 11074084997)) (node (lf 100617059377319) (lf 6641602564839673528336) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023060679) (lf 123158724870216) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 91268994875406) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559947) (lf 3195253) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403915789) (lf 918833290231250996) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 16845537300) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 1044943972181000224) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 936828446616682632) (lf 13087506460) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716973740197) (lf 9372080982320913285148) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206597) (lf 1130533262130511942) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 130853024677926) (lf 2023543) (lf 2023543))) (node (node (lf 101715094446217) (lf 14362001443) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564843) (lf 9371900847131911159852) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 1153012773199069192) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099734106334) (lf 135253889826896) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617434119) (lf 3375437) (lf 2617434119) (lf 2617434119)) (node (lf 22542605918217) (lf 8264952072126085890064) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 139653010145376) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 90169885884436) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835723) (lf 3473789) (lf 112711552835723) (lf 112711552835723)) (node (lf 3154468879) (lf 1008918476918358092) (lf 3154468879) (lf 3154468879)) (node (lf 12322920488879004368910) (lf 2056224) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1144045712696983726) (lf 140753058463776) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46731190509587) (lf 783720897659125804) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002839869819446395028) (lf 9297969753449839362088) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038389123694614) (lf 15838576667) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 8707755016679445807160) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572181645) (lf 963880284506996808) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 138550143057966) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 134149546344456) (lf 1827031) (lf 1827031)) (node (lf 3416479) (lf 135255768875116) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 3277079) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 1135024762163740739) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 123157382692916) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 7305649320498383061004) (lf 1892581) (lf 1892581))) (node (node (lf 84122371432583) (lf 3359067) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447402149) (lf 9371900831738748370960) (lf 128104447402149) (lf 128104447402149)) (node (lf 630859) (lf 1130534357481406472) (lf 630859) (lf 630859)) (node (lf 15638241481) (lf 114359276273686) (lf 15638241481) (lf 15638241481))) (node (node (lf 9961448974183116652550) (lf 918813493921603600) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3154452497) (lf 9371720694350722990108) (lf 3154452497) (lf 3154452497)) (node (lf 123709085556937) (lf 1130533259983028262) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577880275) (lf 114360215797796) (lf 16577880275) (lf 16577880275))) (node (node (lf 6641530511650192507012) (lf 12080930868) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651826838) (lf 8265096200508301541416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 7674476113383164837896) (lf 1827037) (lf 1827037)) (node (lf 140753864818872) (lf 129755526299716) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 872488965) (lf 3227943) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 1143997877900525584) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311429) (lf 117659958689846) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 129751768203276) (lf 1876069) (lf 1876069))) (node (node (lf 7379382255801213173892) (lf 3228003) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90068884478223274941366282) (lf 1134999475275661352) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 1130511268139532302) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389500973) (lf 936849882931986464) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140957193) (lf 1335448) (lf 1140957193) (lf 1140957193)) (node (lf 8929043885775664726162) (lf 116558702215196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 13153894427) (lf 14430134419) (lf 14430134419)) (node (lf 134706483601589) (lf 1153022670817132582) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100615582834823) (lf 1135007169977540662) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416622745) (lf 9371765739143089799212) (lf 12416622745) (lf 12416622745)) (node (lf 6241820749) (lf 6125057697579801018376) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345131196) (lf 134153707094086) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360903) (lf 7822194185559232315408) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035937878814244998) (lf 117661435084876) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676933) (lf 8781587005880947834894) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143965709) (lf 3211639) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915460010125) (lf 918834389742878774) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 1130511268676403222) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909419) (lf 1044949469739221024) (lf 909419) (lf 909419))) (node (node (lf 1204243) (lf 963856087936163868) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 94569274638376) (lf 134702322573461) (lf 134702322573461)) (node (lf 990909030104334484) (lf 140750776918086) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975162455) (lf 8707908129171172032550) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 828746454143238280) (lf 15033172035) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056363) (lf 9372080991117006307372) (lf 2056363) (lf 2056363)) (node (lf 9298167940976408625308) (lf 1153022668803866632) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9408965512754617893054) (lf 8781713142954398154832) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134560903) (lf 3490125) (lf 10134560903) (lf 10134560903)) (node (lf 7046766631) (lf 7822239221555506102288) (lf 7046766631) (lf 7046766631)) (node (lf 128106595147973) (lf 9371909871923351961676) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 107762072190996) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293082253) (lf 3383707) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468943) (lf 1144031963297857622) (lf 7449468943) (lf 7449468943)) (node (lf 663629) (lf 138005219033120) (lf 663629) (lf 663629)) (node (lf 1144045712696983726) (lf 140753998102560) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 86321931657363) (lf 13087637548) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 8264961092519480180776) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 16846274670) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372058511608756486326) (lf 129754720993336) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 120958896808076) (lf 954875276826345539) (lf 120958896808076) (lf 120958896808076)) (node (lf 1564735) (lf 7822338317239982850094) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348640) (lf 1153049057083326472) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3547567) (lf 17181868148) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 1144037459110920259) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 46734412161093) (lf 8265060178308352278580) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 91268860657676) (lf 1876131) (lf 1876131))) (node (node (lf 110511187370119) (lf 3490139) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168319113) (lf 774704908015599644) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758980235) (lf 1130494775330652172) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 130851950936086) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387271) (lf 963849490866397200) (lf 96216999387271) (lf 96216999387271)) (node (lf 368681) (lf 7527055294175667142684) (lf 368681) (lf 368681)) (node (lf 123159329734856) (lf 140754334040102) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007157) (lf 134151425392676) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957683957892) (lf 954870335466537012) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 171527639580724) (lf 7379481350381815316524) (lf 171527639580724) (lf 171527639580724)) (node (lf 1827027) (lf 1152999579059339272) (lf 1827027) (lf 1827027)) (node (lf 2072827) (lf 17181474884) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1409392645) (lf 3244331) (lf 1409392645) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 6346436645261274316816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 9371846809433940754486) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 1153049057351761932) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793767399556) (lf 3211625) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11745452171) (lf 954857689203769388) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301381) (lf 1130538755930636302) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127639725) (lf 891820483057057824) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5435957257) (lf 112163273506892) (lf 5435957257) (lf 5435957257)) (node (lf 33538930286613) (lf 139648446742556) (lf 33538930286613) (lf 33538930286613)) (node (lf 46734814781461) (lf 1130534361507938372) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443547861) (lf 108862791794726) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429642899) (lf 13423370312) (lf 14429642899) (lf 14429642899)) (node (lf 1007677) (lf 117659287601196) (lf 1007677) (lf 1007677)) (node (lf 6241755165) (lf 8707601867903835865096) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 1153049061244076102) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7231862348606289805445) (lf 3195205) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6715398561535624495238) (lf 95667175669776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453701) (lf 117661971955796) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 130851414065166) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017446539126980612) (lf 3342711) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846771849111306380) (lf 13691453516) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436399631) (lf 1130534358420930582) (lf 5436399631) (lf 5436399631)) (node (lf 8523735087) (lf 1107999865461932064) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013707411) (lf 11275624488) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 9297933724652820332584) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653250196) (lf 1130533262801600592) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13798732086116386390070) (lf 1153052357631524902) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 221203) (lf 16912449603) (lf 221203) (lf 221203)) (node (lf 4094074909) (lf 7527091332868290822190) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 108860778528776) (lf 8523620447) (lf 8523620447)) (node (lf 17249050849) (lf 1153056758496673872) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 11208351879) (lf 11208351879)) (node (lf 3825541157) (lf 116557896908816) (lf 3825541157) (lf 3825541157)) (node (lf 128106595147913) (lf 2056219) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 127553281785876) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093893) (lf 3506559) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384971431) (lf 6641584557038233780252) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436416017) (lf 1130512369127571492) (lf 5436416017) (lf 5436416017)) (node (lf 7449944145) (lf 8707610890496253411364) (lf 7449944145) (lf 7449944145))) (node (node (lf 117108525670547) (lf 1008900885470511148) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855654) (lf 117659019165736) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951430) (lf 2097403) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249001705) (lf 1153051259327840312) (lf 17249001705) (lf 17249001705))) (node (node (lf 12751913102) (lf 1008918477656555596) (lf 12751913102) (lf 12751913102)) (node (lf 12819292335) (lf 9371900848231422787630) (lf 12819292335) (lf 12819292335)) (node (lf 141302345490641) (lf 639588115048153100) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260681) (lf 1153055660864077932) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 756688309945958416) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 9298113875234985246772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 108861046964236) (lf 1892515) (lf 1892515))) (node (node (lf 110510650499205) (lf 3408225) (lf 110510650499205) (lf 110510650499205)) (node (lf 828755251310133384) (lf 963856092365504540) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928820162629) (lf 1130531059214909452) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 11006148640) (lf 15906726059) (lf 15906726059))) (node (node (lf 783705509597364358) (lf 1134986279256612880) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466419) (lf 100066027552796) (lf 1466419) (lf 1466419)) (node (lf 123159329702032) (lf 16845832248) (lf 123159329702032) (lf 123159329702032)) (node (lf 68727329169461) (lf 8781695104366632828964) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1252030384766599174) (lf 12214362166) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 101717107974313) (lf 98967589650476) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056403) (lf 747672307484590088) (lf 2056403) (lf 2056403)) (node (lf 2072701) (lf 1153051260133146692) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630683653) (lf 3522869) (lf 4630683653) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 7379454313390888255504) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6912925767) (lf 8265105215404137693238) (lf 6912925767) (lf 6912925767)) (node (lf 7852564549) (lf 936826793187606542) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3375473) (lf 11476787339) (lf 11476787339)) (node (lf 3020251149) (lf 11678187566) (lf 3020251149) (lf 3020251149)) (node (lf 130306155323533) (lf 1130504671472320532) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 1062957271447273504) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114908697059465) (lf 138551552573564) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987297813) (lf 9371864809538799108124) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544200348022960848916) (lf 1130517868967493702) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664461493) (lf 8781587019075087368230) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7896026202252887867526) (lf 14227767331) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548467) (lf 7896125292435443646508) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 7674593206973476683784) (lf 16980386013) (lf 16980386013)) (node (lf 115457101795695841518534718) (lf 127557308317776) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 4764803079) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 9371729694952907980816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 123159664394326) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 1153055654555844622) (lf 7986815079) (lf 7986815079))) (node (node (lf 95117487743115) (lf 3375485) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 16912679036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322848423588385046542) (lf 138001863180320) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 8523735087) (lf 15972810784) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161436819) (lf 918841537642201128) (lf 14161436819) (lf 14161436819)) (node (lf 134702322458773) (lf 6715425583125804515368) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 1130538760359821392) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880247) (lf 1153029269094957112) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663781805736280084) (lf 17046683715) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107741) (lf 112161863598126) (lf 8389107741) (lf 8389107741)) (node (lf 15101321431) (lf 1153035862943596552) (lf 15101321431) (lf 15101321431)) (node (lf 3293443) (lf 135255500439656) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3424597) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999397) (lf 139647641436176) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035209) (lf 1130494775062216712) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 9076897043945958047764) (lf 15503777959) (lf 15503777959))) (node (node (lf 7526974222789667537028) (lf 878294295977984016) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1071961176664260774) (lf 7527028272577902870556) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395977) (lf 1130538757407031332) (lf 53331750395977) (lf 53331750395977)) (node (lf 893033) (lf 8560118002699601379364) (lf 893033) (lf 893033))) (node (node (lf 117108525703317) (lf 11678277678) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669479) (lf 7527172394363048755240) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553853078) (lf 1130538761970434152) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248985273) (lf 8560181070686570725444) (lf 17248985273) (lf 17248985273))) (node (node (lf 122058542596238) (lf 1135019269370642508) (lf 122058542596238) (lf 122058542596238)) (node (lf 17114325167) (lf 9372080992216517935150) (lf 17114325167) (lf 17114325167)) (node (lf 140752589668572) (lf 9002677717688710758412) (lf 140752589668572) (lf 140752589668572)) (lf 3244301))))) (node (node (node (node (node (lf 90119) (lf 3358995) (lf 90119) (lf 90119)) (node (lf 352291) (lf 1008922877850550356) (lf 352291) (lf 352291)) (node (lf 614467) (lf 112162266251316) (lf 614467) (lf 614467)) (node (lf 827427) (lf 9395503116) (lf 827427) (lf 827427))) (node (node (lf 9740205152082650513412) (lf 3424599) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 57728185999369) (lf 9298077826646756917264) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044949476249747592) (lf 16845438984) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638257865) (lf 8707745990788493377558) (lf 15638257865) (lf 15638257865))) (node (node (lf 1171471) (lf 9664225296) (lf 1171471) (lf 1171471)) (node (lf 3154485289) (lf 7527046286976412385308) (lf 3154485289) (lf 3154485289)) (node (lf 6510223433) (lf 1130517866820010022) (lf 6510223433) (lf 6510223433)) (node (lf 16577896691) (lf 108862657576996) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670533) (lf 1135002771931029550) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 7822338313941447966760) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778315) (lf 1130538762373087342) (lf 778315) (lf 778315)) (node (lf 140753999134904) (lf 8781587035567761784900) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 1597587) (lf 3326245) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 900803498022076432) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 109963377180726) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 9076734909961325903884) (lf 1990819) (lf 1990819))) (node (node (lf 110512261177481) (lf 3539297) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044936279962452104) (lf 11275534376) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344237589254090412032012) (lf 1130485979371716622) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389501035) (lf 11140382752) (lf 8389501035) (lf 8389501035))) (node (node (lf 2214731791) (lf 94568201084972) (lf 2214731791) (lf 2214731791)) (node (lf 12282388627) (lf 9371765730346996776988) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 1130538758749208632) (lf 16309199059) (lf 16309199059)) (node (lf 16443662549) (lf 7305739406784581795878) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268893319) (lf 954870335600754742) (lf 10268893319) (lf 10268893319)) (node (lf 12416639129) (lf 7527091331768779194412) (lf 12416639129) (lf 12416639129)) (node (lf 6510321741) (lf 9127067656) (lf 6510321741) (lf 6510321741)) (node (lf 141304224719085) (lf 127556637229126) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221568645) (lf 3326265) (lf 13221568645) (lf 13221568645)) (node (lf 96218610196615) (lf 6715389541134645952528) (lf 96218610196615) (lf 96218610196615)) (node (lf 118210990497927) (lf 138551887888456) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 107761669537806) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143932939) (lf 3277173) (lf 42333143932939) (lf 42333143932939)) (node (lf 90673421238057828838834188) (lf 954862087250280500) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707800064226900869260) (lf 1130534358286712852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930401964) (lf 1071965570347876384) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 114358941237388) (lf 900827138327379996) (lf 114358941237388) (lf 114358941237388)) (node (lf 101716973740181) (lf 6420241649148895789096) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 1130534361642156102) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975260759) (lf 134151559610406) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 828746454143238280) (lf 14362001475) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056383) (lf 9298122878036193493036) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 7231952413996934955016) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099734106302) (lf 17181573200) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4764917767) (lf 3391821) (lf 4764917767) (lf 4764917767)) (node (lf 57727112241189) (lf 9297969740255699828752) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 139654889193596) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 8707601874500905631764) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321394720901) (lf 3506557) (lf 86321394720901) (lf 86321394720901)) (node (lf 4228243495) (lf 1135019266484961356) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 138004279394336) (lf 1712209) (lf 1712209)) (node (lf 131407344877742) (lf 140753326932000) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004465157) (lf 810742495423397932) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857884217955877012) (lf 100066832859176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164807) (lf 16846258284) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 114361557975096) (lf 16577781943) (lf 16577781943))) (node (node (lf 103364630315148) (lf 1008916280780783688) (lf 103364630315148) (lf 103364630315148)) (node (lf 16980091053) (lf 139649654702126) (lf 16980091053) (lf 16980091053)) (node (lf 2089183) (lf 135249057988616) (lf 2089183) (lf 2089183)) (node (lf 3449251) (lf 17181802604) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 1135030262339436640) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 138550545711156) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 90169349013516) (lf 1925349) (lf 1925349))) (node (node (lf 92918464454791) (lf 3391835) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168335497) (lf 9298167898639304491024) (lf 101716168335497) (lf 101716168335497)) (node (lf 876619) (lf 1130538755527983112) (lf 876619) (lf 876619)) (node (lf 15638241449) (lf 1153035863883120662) (lf 15638241449) (lf 15638241449))) (node (node (lf 9731956875) (lf 918841536031588368) (lf 9731956875) (lf 9731956875)) (node (lf 385065) (lf 6715398554930970476572) (lf 385065) (lf 385065)) (node (lf 114912724066449) (lf 1130534359494672422) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577880243) (lf 127554355527716) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822122132367603810436) (lf 12080144436) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653868811560468630) (lf 9298113868637915480104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 76974940848136) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 130855037943876) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409359877) (lf 3260711) (lf 1409359877) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 6641530507245635469328) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172896167502018) (lf 123157516910646) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 130851279847436) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454313395251101828) (lf 3309923) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11745468587) (lf 1144006674530418728) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323595) (lf 1130512367651176462) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315497005) (lf 12348489760) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731789) (lf 1245251) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 117658213859356) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 16845930564) (lf 16309182611) (lf 16309182611)) (node (lf 16980549861) (lf 107763280150566) (lf 16980549861) (lf 16980549861))) (node (node (lf 118207768879239) (lf 13422362659) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416524441) (lf 109962706092076) (lf 12416524441) (lf 12416524441)) (node (lf 8389369941) (lf 6789140484234552836104) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345000124) (lf 135253218738246) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 9297933711458680799248) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 123158993305676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 1153035863346249742) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217707533) (lf 3252619) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304812884133) (lf 963870386016665654) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436432455) (lf 1130512368188047382) (lf 5436432455) (lf 5436432455)) (node (lf 8523735143) (lf 1062963868517138464) (lf 8523735143) (lf 8523735143))) (node (node (lf 1543675923) (lf 1135014318951071772) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 7379472340983537303592) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269653364884) (lf 140754334302278) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826975031351) (lf 8781695105466144456742) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 101165338640520) (lf 15033983072) (lf 101165338640520) (lf 101165338640520)) (node (lf 1126004373065187498) (lf 98967723868206) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1826911) (lf 107761266884616) (lf 1826911) (lf 1826911)) (node (lf 17249067261) (lf 1153051260938453072) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 11208302727) (lf 3539277) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174537) (lf 9297978747454954586128) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 9298167931624653324364) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 108861583835156) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479126669) (lf 3408255) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026049810447) (lf 1135030261601239136) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436448785) (lf 17181925408) (lf 5436448785) (lf 5436448785)) (node (lf 7449976937) (lf 6789149506826970382372) (lf 7449976937) (lf 7449976937))) (node (node (lf 99516071190675) (lf 918841537910636588) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 109962437656616) (lf 65424767508519) (lf 65424767508519)) (node (lf 122609976533143) (lf 16846323828) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249001717) (lf 130854232637496) (lf 17249001717) (lf 17249001717))) (node (node (lf 990895282651824268) (lf 954875284275494988) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4228309039) (lf 7896125293534955274286) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600452128) (lf 1153051256106614792) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3383707) (lf 17181884534) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 1138823) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 1144052852273938499) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 9371864822732938641460) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925351) (lf 1153012773467504652) (lf 1925351) (lf 1925351))) (node (node (lf 110512261111943) (lf 3539291) (lf 110512261111943) (lf 110512261111943)) (node (lf 128105521160357) (lf 10470227996) (lf 128105521160357) (lf 128105521160357)) (node (lf 1053954476615417994) (lf 1130511268005314572) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315742795) (lf 17181098006) (lf 7315742795) (lf 7315742795))) (node (node (lf 11745239183) (lf 963877532305375248) (lf 11745239183) (lf 11745239183)) (node (lf 368657) (lf 7822203199355556839452) (lf 368657) (lf 368657)) (node (lf 1008921229187940496) (lf 1130511270958104632) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 68727329415253) (lf 135250937036836) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7822230220957885309060) (lf 1008905279020490804) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1405154423445291048) (lf 7527055302971760164908) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1827019) (lf 81372987424776) (lf 1827019) (lf 1827019)) (node (lf 2089211) (lf 8707908145663846449220) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 6641584550441164013584) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 7896125297933001785398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 1153051256375050252) (lf 7852630117) (lf 7852630117))) (node (node (lf 1006739467) (lf 3260777) (lf 1006739467) (lf 1006739467)) (node (lf 15772016811) (lf 963864888458526764) (lf 15772016811) (lf 15772016811)) (node (lf 130306155323589) (lf 140754333843470) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 936856480001851424) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5436088337) (lf 116558433779779) (lf 5436088337) (lf 5436088337)) (node (lf 31339638464533) (lf 7822338307344378200092) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135158293) (lf 1130537660042870852) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443547829) (lf 1153030367398641702) (lf 16443547829) (lf 16443547829))) (node (node (lf 12282159239) (lf 13691543628) (lf 12282159239) (lf 12282159239)) (node (lf 516123) (lf 123156845821996) (lf 516123) (lf 516123)) (node (lf 8389369885) (lf 1153011673687425032) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544902529118) (lf 1153051260267364422) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 1006706695) (lf 1006706695)) (node (lf 8486322024707362447522) (lf 7379481334988652527632) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259987013) (lf 123159530176596) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 17181032462) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81000834017453136398098442) (lf 3449251) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062952877763674276) (lf 14228324436) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449698375) (lf 1130537656955863062) (lf 7449698375) (lf 7449698375)) (node (lf 909359) (lf 140751447654432) (lf 909359) (lf 909359))) (node (node (lf 14161191059) (lf 13087604776) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 9371720700947792756776) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 1071971067906097179) (lf 1761367) (lf 1761367)) (node (lf 13798700558169410289718) (lf 1153055656166457382) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 7896026214343152943150) (lf 8389107765) (lf 8389107765)) (node (lf 778327) (lf 1153030365385375752) (lf 778327) (lf 778327)) (node (lf 141304291885280) (lf 129757942218856) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 13355835527) (lf 3490127) (lf 13355835527) (lf 13355835527)) (node (lf 2751766537) (lf 117657408552976) (lf 2751766537) (lf 2751766537)) (node (lf 128107132035269) (lf 138004682096667) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 129752305074196) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 3539327) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384971407) (lf 6715371533333206204444) (lf 131403384971407) (lf 131403384971407)) (node (lf 794705) (lf 16845668388) (lf 794705) (lf 794705)) (node (lf 909417) (lf 8781397866791225835556) (lf 909417) (lf 909417))) (node (node (lf 117110136283283) (lf 1008900880973979692) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 123156577386536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999917328870719638) (lf 1130533264412213352) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249001657) (lf 1153052358839484472) (lf 17249001657) (lf 17249001657))) (node (node (lf 14899396750) (lf 1008918473160097859) (lf 14899396750) (lf 14899396750)) (node (lf 1564855) (lf 9298122879135705120814) (lf 1564855) (lf 1564855)) (node (lf 141302345474257) (lf 78074720927756) (lf 141302345474257) (lf 141302345474257)) (node (lf 3293449) (lf 1153055660998295662) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 1204363) (lf 1204363)) (node (lf 95119098552453) (lf 774702708455473168) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747322053) (lf 9371900851529957670964) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 1153030365653811212) (lf 1990891) (lf 1990891))) (node (node (lf 92919001325701) (lf 3440993) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044936279962468516) (lf 1008892088639291420) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535388872717) (lf 1130533258238197772) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 1044925280483049504) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187857) (lf 1135014318145765392) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 7379517370382741323804) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229187940496) (lf 1130531062167699512) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 64328208916533) (lf 1153049058962374692) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10256777044238822162438) (lf 13087719478) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107974297) (lf 7822230229749414133804) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056395) (lf 828737101985218568) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347548) (lf 1153052359644790852) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952419553314) (lf 7822176171160722800656) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5839052807) (lf 112163608428616) (lf 5839052807) (lf 5839052807)) (node (lf 7852564517) (lf 140747018076174) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 3408241) (lf 13624270987) (lf 13624270987)) (node (lf 3020201997) (lf 918829991696367662) (lf 3020201997) (lf 3020201997)) (node (lf 130306960629957) (lf 1130511268542185492) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 140750642249760) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114908697043081) (lf 756694358065217564) (lf 114908697043081) (lf 114908697043081)) (node (lf 93089501971846011145191444) (lf 9298113862040845713436) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544308438262509879316) (lf 13288128539) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104664330421) (lf 1153035864956862502) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 84122774184073) (lf 14228414548) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548459) (lf 8265060173910305767468) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 91268592222216) (lf 15101304989) (lf 15101304989)) (node (lf 141304358953199) (lf 129756331606096) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1543626759) (lf 3227975) (lf 1543626759) (lf 1543626759)) (node (lf 1384489) (lf 98965710602256) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 138552827412566) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 936830091722489876) (lf 7047274567) (lf 7047274567))) (node (node (lf 112709673787531) (lf 3391869) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062952877763625100) (lf 17046896766) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322920481182422974478) (lf 138001997414432) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 140203773485231) (lf 16375513120) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 945853788350218387) (lf 954870334661230632) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 6936804533563976614036) (lf 98967321215016) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856248672326) (lf 140751447654427) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17114783975) (lf 7674737348549831868472) (lf 17114783975) (lf 17114783975))) (node (node (lf 85837127663781805736280076) (lf 17047249022) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 116559910174766) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 127552476479496) (lf 17114603743) (lf 17114603743)) (node (lf 3318163) (lf 17181769832) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 7527172381168909221904) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249747652) (lf 1130504670667014152) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076870068535266164902) (lf 936831191234117654) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046280383705464964) (lf 774698305241579536) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071952929991475342) (lf 9297915703657241051164) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5436448841) (lf 140754334023716) (lf 5436448841) (lf 5436448841)) (node (lf 893009) (lf 1153022670682914852) (lf 893009) (lf 893009))) (node (node (lf 99516071190661) (lf 11677491246) (lf 99516071190661) (lf 99516071190661)) (node (lf 100617327796375) (lf 7822320299542938452008) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1130534364192292972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443580601) (lf 9002902928456405270596) (lf 16443580601) (lf 16443580601))) (node (node (lf 53328528777233) (lf 1144026463994478659) (lf 53328528777233) (lf 53328528777233)) (node (lf 2089151) (lf 100067638165556) (lf 2089151) (lf 2089151)) (node (lf 1153045214564942032) (lf 82472767504396) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293453))))) (node (node (node (node (node (lf 155659) (lf 3277077) (lf 155659) (lf 155659)) (node (lf 1351843) (lf 1135023662652096579) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 116560312827956) (lf 680003) (lf 680003)) (node (lf 942183) (lf 1062926485121400844) (lf 942183) (lf 942183))) (node (node (lf 9740205152083120300038) (lf 3473751) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 101716168335525) (lf 9371864802941729341456) (lf 101716168335525) (lf 101716168335525)) (node (lf 1044949476249731208) (lf 1130531058946473992) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638257833) (lf 108861718052886) (lf 15638257833) (lf 15638257833))) (node (node (lf 1140973575) (lf 13087408144) (lf 1140973575) (lf 1140973575)) (node (lf 3154485265) (lf 7822194192156302082076) (lf 3154485265) (lf 3154485265)) (node (lf 5436416017) (lf 16845684774) (lf 5436416017) (lf 5436416017)) (node (lf 16443662547) (lf 8560181053094384680996) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136348821) (lf 1144021519413788718) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925142) (lf 9298077839840896450600) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 140754334629998) (lf 680011) (lf 680011)) (node (lf 135256306679992) (lf 1153035866970128452) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 918817896531591184) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 112162400469046) (lf 125908377247941) (lf 125908377247941)) (node (lf 1597603) (lf 1153035863212032012) (lf 1597603) (lf 1597603))) (node (node (lf 110512261243017) (lf 3162467) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 900812294651969576) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 1130494775464869902) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501029) (lf 1044926379994693664) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957263) (lf 95667712712750) (lf 5435957263) (lf 5435957263)) (node (lf 16308953267) (lf 109961632350236) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 1130512371275055172) (lf 14295916691) (lf 14295916691)) (node (lf 16443662517) (lf 101166210285606) (lf 16443662517) (lf 16443662517))) (node (node (lf 12282175639) (lf 963877534855512118) (lf 12282175639) (lf 12282175639)) (node (lf 101716973658265) (lf 7822239236948668891180) (lf 101716973658265) (lf 101716973658265)) (node (lf 8389402717) (lf 1044909887320227848) (lf 8389402717) (lf 8389402717)) (node (lf 141304224653533) (lf 129755660517446) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 10000375941) (lf 10000375941)) (node (lf 127005338443943) (lf 94567664025616) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575462789314) (lf 139651399532616) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241445) (lf 1153029266276384782) (lf 15638241445) (lf 15638241445))) (node (node (lf 15944059559941) (lf 3309941) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739125925) (lf 963869286505037876) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 1130537656821645332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413527748780) (lf 140750776483872) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 114358941237384) (lf 918820090991370268) (lf 114358941237384) (lf 114358941237384)) (node (lf 99517816152213) (lf 6641602578033813061672) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 1130537660177088582) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975260727) (lf 135251071254566) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 84122707067016) (lf 14362894422) (lf 84122707067016) (lf 84122707067016)) (node (lf 1466539) (lf 9371909854331165917228) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 101164197019656) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099733975230) (lf 8781695128555888640080) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4765048839) (lf 3440973) (lf 4765048839) (lf 4765048839)) (node (lf 3825541159) (lf 100065222246416) (lf 3825541159) (lf 3825541159)) (node (lf 12101532530700077006856) (lf 9298113888429124780108) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 6912794663) (lf 91269397528596) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743109) (lf 3539325) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154436111) (lf 1144026465739718732) (lf 3154436111) (lf 3154436111)) (node (lf 5436448841) (lf 138004547862560) (lf 5436448841) (lf 5436448841)) (node (lf 139654017663150) (lf 140753461166112) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 46732801187861) (lf 11544059948) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 7379517376979811090472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 15972810779) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 8560226100085774745656) (lf 16577650871) (lf 16577650871))) (node (node (lf 120956816359564) (lf 1135017070347386952) (lf 120956816359564) (lf 120956816359564)) (node (lf 16980091037) (lf 7527172397661583638574) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 17180983304) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 135255903092846) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 1135030259721961539) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 139650057355316) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 8707601870102859120652) (lf 1990885) (lf 1990885))) (node (node (lf 110510650499207) (lf 3440987) (lf 110510650499207) (lf 110510650499207)) (node (lf 128105521160359) (lf 9372080975723843518480) (lf 128105521160359) (lf 128105521160359)) (node (lf 614411) (lf 675616911731638284) (lf 614411) (lf 614411)) (node (lf 15638012073) (lf 127553416003606) (lf 15638012073) (lf 15638012073))) (node (node (lf 96216999387275) (lf 954842291477438480) (lf 96216999387275) (lf 96216999387275)) (node (lf 385041) (lf 95667980976156) (lf 385041) (lf 385041)) (node (lf 123709085556881) (lf 1130537658029604902) (lf 123709085556881) (lf 123709085556881)) (node (lf 16309182643) (lf 129753378816036) (lf 16309182643) (lf 16309182643))) (node (node (lf 7822230220957885309074) (lf 13087703092) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515577) (lf 6715398563727063498796) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 1152998479547695112) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 134153572876356) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 85771570872336) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7822338331541218279556) (lf 138550679928886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 135249326424076) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454317793297612932) (lf 3342691) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11611234443) (lf 11543969836) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 16845488142) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 1044936275599491104) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5435957261) (lf 1597592) (lf 5435957261) (lf 5435957261)) (node (lf 29140480991253) (lf 123155772080156) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929188018558074372242) (lf 1130531062973005892) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549845) (lf 8707745999584586399782) (lf 16980549845) (lf 16980549845))) (node (node (lf 118209782161559) (lf 13423108168) (lf 118209782161559) (lf 118209782161559)) (node (lf 833265998702641304) (lf 112161729380396) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6241820701) (lf 90169080578056) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513899808129212) (lf 17181491270) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 127005338427527) (lf 9371720687753653223440) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575395639430) (lf 138552156323916) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 127552879132686) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217805837) (lf 3277175) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 1008906382290452534) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005703) (lf 16845553686) (lf 6376005703) (lf 6376005703)) (node (lf 909415) (lf 1071971067906097184) (lf 909415) (lf 909415))) (node (node (lf 82814444134824463330082835) (lf 878297596123529256) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103916265447573) (lf 7527046293573482151976) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098995421161226388) (lf 16846028880) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 65427854778423) (lf 1153049059096592422) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 101165338624136) (lf 16912449571) (lf 101165338624136) (lf 101165338624136)) (node (lf 1548349) (lf 100067235512366) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 8707745983091911983112) (lf 6510338135) (lf 6510338135)) (node (lf 141304359002337) (lf 1153052360450097232) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999399) (lf 109960827043856) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035271) (lf 9372081008709192351820) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 8560226080294565445652) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552868493) (lf 3441023) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049777679) (lf 1144037460855996512) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223433) (lf 1130494776941264932) (lf 6510223433) (lf 6510223433)) (node (lf 7449976913) (lf 91270471270436) (lf 7449976913) (lf 7449976913))) (node (node (lf 117108257235091) (lf 954857684640227372) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508503) (lf 112161460944936) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068439) (lf 16846340214) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577896681) (lf 17181376568) (lf 16577896681) (lf 16577896681))) (node (node (lf 12819030159) (lf 963882476215304259) (lf 12819030159) (lf 12819030159)) (node (lf 8523341879) (lf 7896161322331974303790) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457250336) (lf 1153052355618258952) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178761) (lf 8781713156148537688168) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 1204359) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 1144052856904466556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412128261) (lf 7896161325630509187124) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 101164465455116) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432581) (lf 3318163) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447385737) (lf 918820096091717660) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 1130512367516958732) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 747687700647411744) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222795) (lf 1008885487811190800) (lf 11745222795) (lf 11745222795)) (node (lf 335889) (lf 7895990175650529263644) (lf 335889) (lf 335889)) (node (lf 114912656949392) (lf 1130512370469748792) (lf 114912656949392) (lf 114912656949392)) (node (lf 68727329415221) (lf 17181212708) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1237015) (lf 1008913530995081268) (lf 1237015) (lf 1237015)) (node (lf 171527639580712) (lf 7895990184446622285868) (lf 171527639580712) (lf 171527639580712)) (node (lf 2056415) (lf 9002677715489687502856) (lf 2056415) (lf 2056415)) (node (lf 2056435) (lf 1153049061109858372) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 6715371526736136437776) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 9298077847537477845046) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1153052355886694412) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3309929) (lf 9597722763) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 1008900884732313644) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724033677) (lf 1130493676355878932) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 13153894432) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 79724190736521) (lf 123158389784672) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864357) (lf 7896125283639350624284) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 1130538759554515012) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443416757) (lf 114360350015526) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429642887) (lf 13690830915) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558540946620442) (lf 138550008840236) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305045) (lf 6789149491433807593480) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902398014) (lf 1153052359779008582) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 1543577607) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 7527055287578597376016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 138552693194836) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 1153049057485979662) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136398098436) (lf 3187075) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1062944631225090188) (lf 14362542166) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449665551) (lf 1130538756467507222) (lf 7449665551) (lf 7449665551)) (node (lf 8523735147) (lf 15570108448) (lf 8523735147) (lf 8523735147))) (node (node (lf 12013723795) (lf 900827139132686376) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460773) (lf 95668786282536) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426781003847) (lf 1130534362313244752) (lf 65426781003847) (lf 65426781003847)) (node (lf 17114783987) (lf 7305793459875714990136) (lf 17114783987) (lf 17114783987))) (node (node (lf 18143888187405) (lf 17046683683) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094009373) (lf 9371765740242601426990) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 114358336749576) (lf 8523604055) (lf 8523604055)) (node (lf 3187075) (lf 130857453863016) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3375445) (lf 11208417415) (lf 11208417415)) (node (lf 7046766629) (lf 123154966773776) (lf 7046766629) (lf 7046766629)) (node (lf 114912455598217) (lf 1130480481410842632) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781959) (lf 17181081620) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552966797) (lf 116561319460899) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384938639) (lf 92369446043676) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223377) (lf 1130533259848810532) (lf 6510223377) (lf 6510223377)) (node (lf 909393) (lf 1153012775078117412) (lf 909393) (lf 909393))) (node (node (lf 86321931657349) (lf 1008913530458210348) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730988573316399126) (lf 138549740404776) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553951382) (lf 1130534363923857512) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577798329) (lf 1153055657374416952) (lf 16577798329) (lf 16577798329))) (node (node (lf 14899724438) (lf 1008918479804039244) (lf 14899724438) (lf 14899724438)) (node (lf 17114325175) (lf 9371909855430677545006) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942032) (lf 1152999579327774732) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178765) (lf 1153056760509939822) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335435) (lf 3227941) (lf 1335435) (lf 1335435)) (node (lf 125905692598437) (lf 783709907710230544) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840344261) (lf 9371909858729212428340) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 8560226075896518934540) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370117) (lf 3473761) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044928033423917192) (lf 1144000077460652060) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162573) (lf 1130534357749841932) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 140748494503968) (lf 16040943787) (lf 16040943787))) (node (node (lf 9346855575561) (lf 1144021517400522768) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282405043) (lf 7527091322972686172188) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 1130533261190987832) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798452) (lf 1153051257985663012) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10268893331) (lf 900827140072210486) (lf 10268893331) (lf 10268893331)) (node (lf 12416639157) (lf 8264952087519248678956) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967398977738) (lf 882780298318970888) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 14020088513050675216444) (lf 1153055658179723332) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 9463472261) (lf 3178809) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 9297915697060171284496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6912794631) (lf 116561655005256) (lf 6912794631) (lf 6912794631)) (node (lf 6778560549) (lf 90169483231246) (lf 6778560549) (lf 6778560549))) (node (node (lf 909820592747806859) (lf 3457393) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 7315234853) (lf 954858788715397166) (lf 7315234853) (lf 7315234853)) (node (lf 130305886822541) (lf 1130512368053829652) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598604) (lf 936857579513495584) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 79724123619464) (lf 10940022812) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337380) (lf 9371900838335818137628) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319301) (lf 16845946950) (lf 134704470319301) (lf 134704470319301)) (node (lf 134705544077493) (lf 127554489745446) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 101715094462613) (lf 14227767363) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056381) (lf 9371864818334892130348) (lf 2056381) (lf 2056381)) (node (lf 14832804045) (lf 8560036922513145774088) (lf 14832804045) (lf 14832804045)) (node (lf 141304358887647) (lf 130855843250256) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2617368583) (lf 3293511) (lf 2617368583) (lf 2617368583)) (node (lf 2751782949) (lf 7527082309176361648144) (lf 2751782949) (lf 2751782949)) (node (lf 57729796874309) (lf 139652339056726) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 9932374036) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049483) (lf 3416479) (lf 95118293049483) (lf 95118293049483)) (node (lf 1433647) (lf 954875281389813836) (lf 1433647) (lf 1433647)) (node (lf 12322920488879407054862) (lf 138002668584992) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 140203773452463) (lf 16509747232) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1220629) (lf 963877533915988008) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 7379508369780556333096) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12617996332616565440534) (lf 140754334384208) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17114783959) (lf 108863999754296) (lf 17114783959) (lf 17114783959))) (node (node (lf 85837127663780156267462668) (lf 918844288233209928) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 117659421818926) (lf 12685058205) (lf 12685058205)) (node (lf 1843423) (lf 129751499767816) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 130857722298476) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40134926016521) (lf 3539285) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825541129) (lf 9371846788543219826704) (lf 3825541129) (lf 3825541129)) (node (lf 936859236700815496) (lf 1130511267736879112) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1908841) (lf 10066591766) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980976582794) (lf 783705504496336912) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1071961176664260750) (lf 6641602571436743295004) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223437) (lf 1130504672680280102) (lf 6510223437) (lf 6510223437)) (node (lf 860241) (lf 107763145932836) (lf 860241) (lf 860241))) (node (node (lf 117108257235077) (lf 13087653934) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968418967) (lf 7896107275837910876200) (lf 135801968418967) (lf 135801968418967)) (node (lf 778333) (lf 1130537662727225452) (lf 778333) (lf 778333)) (node (lf 17248886969) (lf 1153030369411907652) (lf 17248886969) (lf 17248886969))) (node (node (lf 158331889221648) (lf 1144026468625399884) (lf 158331889221648) (lf 158331889221648)) (node (lf 1597507) (lf 7822239241346715402292) (lf 1597507) (lf 1597507)) (node (lf 140752589668560) (lf 1153003977374351372) (lf 140752589668560) (lf 140752589668560)) (lf 3162383))))))
set_option maxRecDepth 524288 in
private def p35212 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f7442b48c991ae2322886c01d020102261018059010f19948864001810e0004044517786f609628bac4010062106a8b9c6970dc942c60df90b0a2e31ef43735101856a0f32429d10110a545be0f08192a2db080c3328371048145ae101866704810a3e337828ea2d30ff48b3c5e503ed459644b882ea2c7165426051618c5a1a0a8afc6710ed6187437550fb85d208fa2bdc40b08da43ea2bcc5790b2615ea847c07b211d45762918576a01b1024806515386e2454a8adc6630ab611023fad14300b622dc042838b912e1fd21c4c38907820e2a8acc03f026e449a876c20121d9454e1019152a2af0b7c373515584060b9c11f810b1056200e4668802a2a7197c0318240888f102c2235151833a20b4405c8b91015453e03a844a86cf08840c4836386ce0eec1b1514d8b6e452e2ed85f8a0d301ec83448cb8352178c2bb48a98c121d4445488d9119543063b090c0a293081c024822ca28f05440c550178b6e17e2363c01d01c2405a362c6c70c1a1b1241ac8e3118220d28a2c1e702a2405a8a1c65d0d05450632982348a8315042cf513f877244f62ef81f8a27716e488a425b87ea0fe412d51398b7a445289bc3f3070544d643288df10e13efe7df8fbb0dda3ef2899c7950dcd0856100803505860852898c151032144be0c38360a25b2aec895c307155d44a655d86db15b9449e05b80fca24b165c1e6502fa05e167a891c209224319e412d511f82360abc05b82da8c0310242db85b9086917fe300858b0bfd23d647a884b876e213c425511d8bc615ca88dc375223323bc41ec8d51079445e56c81fd152944562ef85f8a22702dc07d51118a4a1c42461c8d91185443e10582af004d44361b68240a217006431451098806019c22048c591722312883c2090cea18a2882c6e90fdd440e14982d2903b2074880c8d90fe120de4668836a1ff1ba44584cc79a460cd466350fd8a72238443dc8d510f543ee022843291bb18a43cb870b0b3d1f8e46e87e3113617aa3cec5a70f391066200841890b7235c42d50f9a1f23a9c12f8e9ca1f309dc1358e96800b001406950f786da2d9a87ac201042943ce03580aa8f3b1e3c3ce47078f2e1c1a878c4010c62117c20c50ef8dca0ab41e647078e0e167a876c3350c6600e410b50eb872a209c46b883ea1d31cf43d650e782a20632872c1f707fa0fe437350e38916169425250e18352437e2f181fa820717941fe87c881ff03fc0068102a01f0fd480750dd8b7e107426150db87b21abc3d050d98b4617a286bc7930b821cbc3d850d58b1607e23d7c5c50f5d434e27a86d11f9d06563c987ad0f5e1c143248628831f063c0078194a1a3081c021865106a60a4c11940b387c60792058c0b3001602c2867c04f085d113e03c844ea19b1e543ab87c70b261c42865c5ed0f7243264748898889f102c2b88677089d431e1fd87caa18b191421650c38c8e0a2c348428f84120de41478258955b18cc10a4aa395461b6c55650c187ee1f1285fc53f0a86167a85ec66f04b142ee19383cca1731cdc3c350b7863e0e1285ac04f032142ce8518840a16305440dd47cb8f2a1f2a857c8b9108542b6204820700a2009a855c5230b3d42a6235909e918f192c25e84348fbb1f7446350a79962167a852c65300a210c2851c8d910394286237909f8cda4272412c15307991f863f088248893102c224509d8816112a84dc6730cf60bea847c40b211d42661a486510e121d0284bc21d004d402e32686c290e7402c43950958d2e1b82849d06f11b542463ca825b0cea19e43e5508f8cf6112a846c67904b1422e104825aa113142c2fc50878b7a2052842c3e31ff121be43788eb1131420e0c28173004d42060b7817f004d41fe15682fe9ff3170c7fc507d8b7e152a83dc40b089d41e683285eca0ef102c33d844ea0eb082433d825aa0e71f443e68c60a0e3148c2a847fb919a1fea837c8eb10dd201e45c8806907716e426147eb8fd620ea836c7930f5d41ae46c8852a0d319ec12c488191d62202833c80f11351f9e3f38872a0cb401444d5063910223ac46d4889914622223f2c7e511093ffe2e38ffea0c320e446a8810a0bb172482e47c58f2a1f1282fc85311b222ca82ec3e703d5416e1f88bd8a0b31a5c36050579072235447050558fca20f41ba50538ce21b82828c2ad05f5413e15686bb043e0b52826c6170c3a1b82825c60b0c1a1b82824c7e911c9411e0c484290aa522fe3f388bea0470f5c811504591d2236a821c7910bb21b443da5041878e0c0a81fc0f303d540f6105820d079940ee15682d8a07304140fc50378926167a81ac79307ca1af43d850138f1e404a407c8df101d40ce10d83dd05a540c608c81f8a05f05640fb502d881a103c2cf502b8a4214f2814c5210ac1409e07a822505b540960af87130a99408e2da86ab0f41408618f901f855a0f741e6501d83a216d40ed501b87be40660bc81e8a02f07ac0f383df032140561d081cca02716d43cf50118302073a807c1a703ed40363278432914f206c374c8d7104d1b9e37386150dd11f5e3eb88a70c11402e46088f0a013054401350078a461532802c8df11b923a647588e88fdb23a447887ed0fce236c43987a12007160426f500187ba0b527ffc0f7102b0f8c0f547e98fd220527fec4f51ff717442f64ff982f607a22f8c0a7039d17be2f8857f0bdd) (ReplayFast.packedGroup 6 0xc62404c06b038202ba3ffc6470461017685188b32285001e02e87ff1012001c085522d8e6e153a915d0b3073148a602182d6a44f19bc323922584b2095c11990210461488e3298232a4430f0c16c521f808a11dc056521d8ca608c290dc06b038202a290cc0430459485e03784730159462e037918aa42b0fd41e64b69871e0e241b58b68a42705e41ef85c703d1132e32f8271047d1316262858f099547b6374917d22d600748f6517d8cce019c374917d047d422e17b8675211547060a891c0a0630bdc81850f1916641ac27690f0a4231c8c314520f8bd61f6444d520d91da1ee2905c2b50c51151e2a38434a413185435f52078e6e1522902c66922e5480e2a48190a4031ffc08551ffa09a1daa8fec5bb0f5147ee1de81eaa2f7018c8bd51f98ce641ea8fbc5b70a9547d61fe91f38bca07e28f8c6310d0547be2dc84c0a3db0da40dd51eb82ea05728f4c62f0d05479e31d841aa3cb0b9c11f51e3808a47863228430a3bf0c840ae51dd864a057281fd03f1df609ac77651db8b7e47662a585990985475e2ca85f8a3ab0e941c451d3886210bc327854ca3a3177c0fa51cf8a8e40328e6c06f0891472e148866f0d2147262f281faa38f124c05f51b399e6167a8d6c7db105d463e3208690900f201c785518780be0b9c32f823e8e0b1e2c3828788a2cb192c218515b8cd21a443e8904aa2ab0364013515191da401442750e987ea44f2871c7d10bfd3c2637c8f08a1b716f40f350919e0a116478650478b26153281fc28104ce3bc2818c67504ad201e78284531dfd00264038008889b19ec22650238b5217aa3f6c78f0fd92ab681691ac91d7017c8aa47f588ba1fd246fc65f2365236602c915091ab082484848cf8812471a466c36d230d181603186049183019c8b248b98806456a457c067231d22b61008aac91571e3c86d48a38f2643a2450c4e921c5225e2df904683b707440ed48958b8e40fa3d1c78f0f45084e10082128433080410c42178402085a0eec1d103b9077e0e881de83b307440ec423b840608ea220c403088108fe101823e847b080c11e489387f240c23ddc7910f751ede3c887b68f6b1e443da484f8f1e408a3cfc78f0f3d1e863c787a08f731e443dc4817909e205a402c8a3100921d645188a090d7228c43a484d914621aa3efc84d0fbd211642688448fb7225c3ed47fd912e1ff2434c8c110d1218646088609073235441c47d991be1f621dbc8df076d219646f8864906723ac419414f91d6053a448c8b9119d0aae46682aa8ff323643fc4609915e1822447c8ad0c11223645586088b1322542c4488b911e1622424c8910b1120ce4458588900b224c2c447d9911a16221dbc849076d0aae41982aa829f20140a740098fb200223edc7db00111f7e3ef8008a2d7019c8b5514f8816453a12dc20904b545061039140a2231e5c88842158c7208523d7c7930f5d43b613d90eca19f102486748c78812231a862c4092189430e33790c28e231e5c38842b784160ada3e1c7950f851f1e3ca87c68f931e543e442578412095a12ac20904a912562068494846b081c11a4233840e08ca117c207045d08c6103823084a70824129442f881210ba21ac40908691a863cc86a08f5b1e4c3d647ab8f261eaa3d4c7930f511136205844c86570834195452f881e14ba116c20704591ec63c987b0a0270f6c8094431881210c2216c40908590e0603b8380a33f19dc8cf428f80ee0a3a081c795020541d603d9074a14b102485250358b8a40d28e3c4b7086147161e383c30709470e0cf8026a383043401350ff8e5e1f52120c65f040643fc12042dd86960f3216bc2d7077a0b728dfc06f20f546f633b909ca37719cc84e51b98d2e1afa42fc64b10bd40861f99020a36f19d4370517780da0a348bb517b84de45ea8dac3f903f1431e2f090c6908722e44218398a197174c86548858b1222142b051b384de021c87fd0ff0d054236006811a870308241c0908ca363082412d81f286f708241bd867904a91b1e2e386c6a2ef08248bb51af913621e646f8878a35b1c1c2cf81590a5d41de03d90768a8b05542cf45418a8a150220dc401083546ae1018240a2f7080c32f917aa24301dc1048381224141a61049068a1f7080c87d4885910a2354447506986f241a205cc0b90b3d46a603a907aa34f04ac04151a58c5e450a8bbc67922ed468e34c859ea343441404045658ad61592418c8310c122134457519f881601e42b8844ca33b16fc2a6444b881601bc225518784da01643329186a33719a434851998c7614dc390515184da235e1b690eb010d1ffe46b87fe904f016c0a683710ab645448b5419b904e235c41f8396800f001c0cd484791d6211c1db5197908622e43f951958d1a18a28c9c3f903e5464630e86e4a31f0dac8b5518d808202aa8c5c40b0cda11cc2255189841241a28c3c0870e0623463aa88d1106146163b38388a17b06f40574553841242f22a7c54f0b1a154a42ec7670af110ce20484329007200c42e51838b86079a8c0c60d0dc945fe2cc85950ae5202646b88088c0b1814301917b86d6090242fc409009645ea42bc85f10ae1d521a7c34f068a0f32043c203010d06760a6819ca2fb0b7c08d516588060dc48ad916b22ca217a8bdc4bf086115962b2859ea2f31d5c31448d1909a234a42bc89711a1096610482588fbb)) (q (ReplayFast.packedGroup 6 0x46629fbc64d059e08c29fac6710dc94fce13482e706d64a1c882823aa7e304f401f80aca7df01d424252438b6a0f6c3d0416980f6490a004c00902d14fb625a82d8a7d7211c44c53e98ebe15ca9e6c64b008a11dc9e653e796b20c4c5c953e58f9a1eb29f1c7230f594f863918710a34301648d090faa7bf294c1848a46a7bb229c87d53db8cd21b8292ec27724b94f660279146a7af016c22053d58d2e441a9e9c64b27994f4630a86c2a79f089416953cd896a10c29e5c26d01092d6e1b68b5aa7931cbc2a653c7816a0484069419d80ae0672451c5c107c2228a9e2c353045d4f0e06781dca783192c3248548a77f178c3b381b90aed4ef63cc869d0b3d48b60c4922ca777417402392f8a77306cc0db8026a76f174c3c881d10b521f629dac2b305fd4ece204840d09811cee2d2932a8e531ca439d8628a7630fd42f181b903ed4ebe2e785d318bd4eb6243847f0cda41ea9d5c5a903fa4e3a9d4c3f5034e07ca9d3c5e3035207d29d2c4db110f1f9c44353a38bc606a40fb53a187ea06d40f9539f8b5207f49c7939da0ce17aa9cdc4f70ba24e662d481fd272f4e3c9cad0670bd94e4e07981eca72316642ca8576a71f0f5c06481dca71b24fc0fe8902a717118422f8deaa7133e1c6e884651f2d4e162e187d30e5e4da61f387aca67b172499e52f98b924da278cc3ad27093bce1de83b9048a4be26d9cdb31e3209c477953878ca208d29b7c5c926dd4e16122829aa707144c0a3538187f60c063af85e10f8d0bf618083c305f94dfe0bd9182a6b30f7c9ac48ab8b4a4b5c455537d8a4220ca9bdc24307114de60bd854aa6ef122c95e5375835a07329b9c5dd0fa20fec3e453718b7a406a9b7c17926d14db6076905ca6d716ec2ee87cf0bf94da61f381e8a6cf23bc3db536581da079a12ac67904a94d8e06081e486831c6c1a05361a67617fc2dc8516a6bf0104056535d80e6094a994d32911c14d6e2ee85fa8fdb1b443f6535982f207929abc64d04614b9e0af92e6a67f0f5c958871b102e239c99f53558b621e829a9d1190f754d46326822ea69f0cbc0ef534d909e4d2e46d934991d24d1e1f792f6a68b0ef41dc83bb04860bec3de8384a6870fbc3db53418b4a1ab427f932a867f0c74108833ea67f1abc2d887a2a67b0f9c836533b8bba1f442fd53398b6222aa99bc3e71ff14cd63ba8578a66719443c3533190ea4cbe27a85e8a65b057c29d532b8916129a994c87b0a794c9e1259136a5ef176497b532582123962991c8f310ea4c8627485e8a63f0f5438d879ea5e30f8c07581e502d605dc04580a1221e4bc298ec48b10654c6e28785b90bf14c5e0739316a63340c41c4531781b6009a98ac7670aed4c4e2ca84c6a623192c219530f900a2392986c31d20ad4c2e95184a2a61344643db53078916128a82bc71b20ad4c160c0854ca60316f498053038bba1f3c2fd5301a10e07a402380df02d6009a82bc3d520ae1e7a97ac3e325e94bfe47487b8a5fb143c2fc52fb8a4e057297cc11305f121fe40b887ea5ef1b443dc52f58b7a4a82978c0eb03ca0b64169817725e14bce16992f18c9a08ca977c7a505a94bb610d835ea5d7148c2ba52e981d64172973c71306c10dce11c8372a5cb03ac0f252e38b764aca970c48b09bd4b7e0c08360a5bb01cc01352db85920f3419592978c1e4a5a96cc5170bfd1fb63f687b8a5af239443a85e8a5ab03bc16c51ff8ce247fa969c5df201d4ade3c8874d063a4ada956c3f925594b4633b8446a59f21cc26c52cd8bb2122c96352cb81821a8c16c52c98db61ee282bd05706814b1e3dc887309bd4b161e382d4a58703040ef52c1830e07a2426c84d11e54afe39887aca57b201447952bb90f614e295cc72f0f594ade47a87baa56b1d343db52b38bb617ea958c3d10b56033c957c16703bd4ab608a913ca55716dc2fd52a9822a0bfa953d04b2335222644488f2a54b19dc22552a3909a2392950c0eb03d54a7e16982b10d7d4a762a4929b809e459294cceb703ae39aa94bc61d0d7d4a5612182f8a52716f40f5529180f2112291fc63f247d4a3e323928d808608c2945c273247d42ce926833721654a2632186451f314a1e02a812301014a163f786e9115d4a0e0f88540a01301c480452818cce08fa93fc1530655422e039908aa4fb178c0fb527b8bba1f1a93cc075237549de3238690a3cf14dc8f3527580621fd2939c4df24e31f9c424503180e640c2937c65f0d05464630b9190a4b3194c92c526d8716020a10bc2750c7a0cec10b5255809a4952935c709065545be023916ea4d3095c8108258a4cf01dc1bc8258842f085c932c82307160202931c04d0ca20d6c11952619106157292fc04b085d15b62b6907aa4bb18cc91f469f8ca6014421a42b78d3e0ada92dc031010949660288432a4af191423a88cea39f013c8e748cf8096233a913c28b244d43ee33090faa4ab0a54323925386a208ca854c07b2151493619b924ca4a301e484f524f8c7e1062922c66d2489493631e8216a49712443505249863e0e1a859d0b30729491e882823ea48b11bc8a752438cf6095a920c06d015d423609d908d015548fe01a82bd21e948f6031836b235548ee05a88eaa47321ec44552378ca208ca02ec03d08aa017410b5235863e0fcc1c352338b1615da918c60b213948be1ee903a906f068c0ae4319906e) (q (ReplayFast.packedGroup 6 0xbe433a953d80da0962a9dc7972959536681980df29b154e62288682aa6f01041b14249a98e18a43b282490709547e1fd951eaa6b0fe480f553381e20b4aa98c76703720e1aa38c5c328e1095612a907504a601dc2bc552f9b6a09946f55527863e53dc81087972a4d23562f283fd11a954b6190815106b952ae2c594aaaa57175c39d55298dce3b9aa93c31f20420fcc3cc944eaa4b06a40e455238e6e06041b155218ce21daaa54d4a91025547e36f86dd2959547639a822306c5546e8168194aa3308841b155178d6e1ec2a8ac3fb0dbe0beca89c67928e554461fd85e5205a18a4a5e86df0605543e364874328e554362c68574a593176496454dd87fa1794a6e550b80d201c40e3550984860e12a83c68f0f154b761e083c725b9541624584392749540e2c68599099154060c0832129e153fe10694b0a0330f741fc93592032037c078858b0b22224ca748026a9fb03043d094fba092508aa7cd005101e16d4a1187a101821a8c91753138b164c4a965d005101e0f742da92e728461e841e392caa98f1e64a6354f787ba089c39a835ea38706948e154f580d202b2a53c0f7294d51861fe9460a9e7089c39a8362a9e3067c97d54ef89e610e426d54ed839e072403580aca9d716d43d054e98642407aa6fc5b507b6537c0ed54e78d161cd43c354bd823252f2a72c22502fa0d8aa71c30f17c151b699c92a328d94e4e0c19392a9c30a7403682a4a9bf412480954dda9aa4d62a6dc225222553660788026a9af1c0c3ee54d583f202dca4754d38bca403aa68c3cd03f2533e05d948ea99b05c40c18026a997032ca54547d8b7e51f2897c3df225d51b62d886af28d947ce15091210399235646a807323e546063059180a9930304a1154c785620f32a62c6bb083d530e7738ee30dda3b92a60c3c7077a482aa5fc3c7077a0d7aa5ec117004d52ee0b68026a973121425a8482a96f07dc81781baa96b0c8c38854b385ee47ca3eec7dd23cd25de1af8361009a08c24b9c97312ee18a25dec6ab177943361918727219946fe28c91bea18f1d7c86354b18642009aa57c7350f0552b61ee901f207a0c8c31454aba22607e2a2cc5bf083a51642a454a990d251aaa53c5c703d952968cc8364a9470604a2954a1848a046417e52c18b8e0f7c960889503d2224c363949f82e2009aa4ec2fb292e0bfaa4dc04b090d52560f4949503d5482e81e920b0799526603a8482a92f01cc12c5495808e03f2893c1eb03d2011c893549387f641faa48c32307994fce9f98364a8ef0f74a3b548f83ee07e4038811aa7df447c9f78069223d52360258434a91700740dd5489862a2ed2a43c5191da9521603491c8a9070ea4a40c31716e946fe24391bf08f951fe0368252a8fb1074260547ba8624fd4081547989f23b52a3bc2d528eb0d0c1e654738bca0ff43e55471830e07b2a37c6df0c5151062e19440a8db0334a35c4ed265551a6158924aa8cf404c0af87130a9d519645391aaa8c70f8c07b82d8a8c304148f9545f8dba492aa2ec7612861516e1ef92c0a8b3166426053558d524d52a2bc1810a9d515611182a4883f107c32a5453883a153aa28c84f0b6a41249c7544f8c521d941268384a89b088c31453f3878e0b6a3b2c75b0eca18a29e5c3df03d14bc610d82a4a5db50e497842178072085a865c7912195472e23d91caa34309a48d051e580b24fca814c0592795017631f805c8d8f0034363473b87e24b2212dc5cf205101ee03d825a855713a439d41d387ba4bb202fc05f23c9053e0e9814e840b081415553c387ae4f0a95ac3ef256950a61f09428a8470f6ca11524f807a493a940c06725014f1632893c4a5131904944531f8b5a4c7a8f3c03b23cd15b6339856ca5430f8c95052c18b864b02981c5bb2605461e13591869173019445c44bd8c9a12f2a0bc34b282d151e3278546a43b014490e53698b924da2947c297251d478e23c91e2889b01ec226514180a24502a25c3fb0dbe091c82854498b4a13fc2f653c38b664f0aa23c5df0bf55116852885f05a5510e0f593bb01f951060f481eb016e420aa1fc18503d94b9e1ed85b5101e40140ed92e7202544de1219136a56b175c95a543d8bba0fdc3e3541b8b66506aa1dc7370a994c061f19300a5bb0c8496e543981d64d62a1bc0ed26fd50d62e79022993332642cf531987fa07e2019c5e507fa1f2c1d281a726324722004c0b500660022a19d0c90f6d4a561f99294a86317941fe87c6a85f122c2d58588a85b162c2c993058e6e4c12a15c1a707ea0e0aa14c7310f55509e1e383bb04360b5296ec2fb05fe02dc96e52c587ba4b141af542587ba0ea410d92c525d9508e2da81dca84301cc891541f8b8e07aaa0ec6bd0f5d506e06581dca2f31d748bc51c987fa472225ec049059e08d2258c4b1097a167aa0cc0310c621fd212dc67b20f6178c12d81f6a74b175429093a50abd45be01786330fe9443602381e1221a45baa0bc15324d5132e02c84ca8a8f013c2a3541588ee0114057541380d605440de81baa8231a5ca07c6730dc15036005909ca817179c3ea54098dc21d7c968540786d60902a02c4b50d7d500e07786bea80300f431f90f4a217006c88553d388ea4f4a510ca2102ce28629ffc63108314ff623493d2a7f711a49fc5079a0f21e829fcc4b521494fde33986e4a33301249fb47dd8fba) (ReplayFast.packedGroup 6 0x87404e82a4a41b302c62d95ef0bae4832b11c20704120a7295cc5c12571588624584ed09bd2fe636886d517f1587e10e80f505ad587601f80faac370c941c3561990361ba494051ad880646b2b0bc4f909b158561d18384a4231ea48bc44b1896215223d4c5c50d6e1cb43d447af8b8a1ebc3d686b10d6e4842b09c66d0c5158461dd8386ac1f1cbc3d4560d8f9a5172a70c3f529c146b603391ad2501582e34782a2ac0f581c94a56098e26401ab03c3c7226d57be1ed95eeac0b0c9489b56038a4e14941955601879a0ade17a82b6abff0fb436985d7256d446e1f7874d22364ad2afec16102ca1f7a019c761006552b69d481a7295a50aaa65d4cb11c557ee19283ccabf3191c11955f78e4a4442afad5dd05ad57ce32382d6abe356b42cc90dcabdf203c802901d0672404a32ac4270ca90d060b38340abdb1ccc392946eabd70cec80955e98e661e2aaf3c3d30b5e059c0ed55e58eae45e4195842702a6153a82bc5b502ce415aaf1d4fd20924d52af0c19f0655577e335876aabbb014491155db902220e419e55d9860e2e7aaebc0690235575661683911815574e00780170151574639986288f4716d41ed87a32845573e16c82d5009248daae6c40f0812152295fc3e1257d56fe39885c52b9151be36e946eaa8356fcaa080fcab97002c0c655c987c255fc3d855c7a1ce20d2ae2c361009a0d7aae1c0410535570617c82ff2a8a441aadfc015001603f2adec3e10e7a17043d855bb8852062483e55b98b7e13242cc8550ab6f20d4021835ca4d349a4a4455b58b2607eaad9c26f1b8556c615980e1238d56be29195ad883a41f2993c1b5264d56aea368c4cab53040c3b69472ab4f1924360422b84560d8aad2c07705f9568e105820905f520d61ae958904610b1641a82c4ab431d343dd51018f324402acfc5230b7e567620e8548ab3718543605599836a06c40135597ab2601dc17c54918f2e5242acac04700920d8aac9c2ff05f219d412c53e58b8a0f8439893e4a15716fc8554d999b4e366c1328d98ab230ff4a6a558f8016046a15bc0bb056d56362e4933d2af21a5c081558b8e621f349b4549fa90a02aa9c9c5c707be4e4a44ad45b07be171c90988950d8e527c9e5553187ea54c24f9c9f313ee009aac2c7370b865612ac4c35d0ca20d82ac3c0790375485618f9214a89b1d0c3c1512f830e44bc1b18323289956160c39006aaff0d7c3268976aaab55543d0551982fa54622b0c5d520de220426f85870ac155be1838bb4aab316fc26055558afe1ee2a70c5e3037207ea3d1c8170f4552b6aac8386a95336dc6d5827b1b7d4b762cd85910a953abeaaa8d9d1d4209c47575269a9020ea41ee94e3290249a43c994a90b9255fc3d886b30d72074c4e6832107820834156956f07ba086c16994e125ba19a4a5654e181be538401355618bca40b2a55c6692ac152a6a5494ab153952a693495850d4655fc81a9481043631342d980cb295253640af83a906c55616934957f295652041ee87b10b820ea410d83dd03a60d8ca5f832105b6011c0c65583855a0b52a55cb2f29020e9c10d92690e6240d40e994e506c652fc626815f0b66032ca6c881310d252ac351946aa9570f049348731206a520410d83dd023a0b6ca5587b0a58f1764963558180d201b417c557f8e6249a2abec1ab264d55ee1e3834905a955e63c9943102061794338951aaaef10d434f804b05a555be1ee82252a65551630c861f0dc154ee1ee82252a8954a62f181b703f5536606581d8a4d349a41fc94d8aa3f165406f80bea9fb0f6ca0d54f984fe0a0c1348f289b73099c6dc54d9a4d20ff4a948c62a9670f6c80e54838a521d6439394b4a4d3538ca41926929b252ccaaf54d9a4d20e7c934948329c60ab4a6c867528ef51dc37054d998c6538c15682ff185a0fbca7c526998c2538ca41951f0f2a27244e69269203e0914a6c94fd165d547e4e489cd29c6549ca7182ad18c630b41f794f905fe520c63094810cea27244e682ad07ba086ca7e824505aa2cbc34b94d929ee54eaa7cd4e318c21b4427c94f8a907520ca8f555f82061dd4a39551fa9c60ab417c9051139227341ee8119022e55bc3ca951f29d2089ca5e82d505a6011c324955eaadf27344e494e320a20ab417c84f90d923184631904b29f20fbc616831f070a19c4ab754f98bb204144e489cd07ba4bdc96388ed091653e46268b2f294e060c0b894bcaaeb3aa41b68eb0aae71b4477354778f3251daab8cdeb04ee36d2a3bc69728ed55be81087970f3218a2a9dd53b220d49a615687952a2a4084934949700ee4722a7cc3db29f152160359484a9b30f1c19094d8aa9f0304aa747a391ce1e8aab6c1f700e207e2ab5c3dd030603c40f2556991b6559e47492b4aacb164c0fb556398fa0a0464354fd84360f741ed94fd03a60d74389815f2026412480e54fd8b6a0f6c1e3942720661a8ca7e55618cd61f2aaafc3dd06c60d8411294b0aabb0f1c169555b807e02aaa97d52f1b85556633c807304ad555eaab827904da3a5aaabcd9b04c23662aaad55504de09b46d355559d4e0a146cd5553868e0f32aa8cf2b1b8609e477b554f8fd2508aaa6c31f0ec20e12a94cbe10da61f54a94554b8d1e0a82aa4c52f2779551e03581baa5970f6c9655545807e0b4aaa1c2272589550600781baa9a31794a68553f85fe)))) (q (q (ReplayFast.packedGroup 6 0x974870545d809a0b4aa25c0f303cd50761929136a7c74eeca5e5353834e0722418c203106208f246ec67711b94d1615483d1076d4b6e36d9620a26f0e8c89b51bf8dce19f2870c15b21c252248df927da6d20f9c2e4879329c60fe415683cd282e07a2906d2f9277606428dfc15b21c2522499e93690c92172435989c9139a28341d187650c521a1c3c450e19cfa056a827c3e307aa4d5498f8c4d18aa05eca53501da00a4d5273ed48918c2318c08e86d109f23ffc6268c6d8a321aa47e78bc99f9a412c8dc4bbd8e0e1d0232ac65518da1ab45e446558d522ef220fc3e52839056ea40841f02b641cc0ad94e32912195420f4a11843a58ca32ad26918162cbc6af9049189a31544e489cd28960ab48fa8a110dba1ef4af686550c5244441dd8329297a087461d4655843e1a3435d8654942327344e48ad9075a28442f29473292656a4a508773022e39f4b12908129e2009a508c3fb04862a743b083a32c2a4d14193904f28dd28361f293e2883f538ca44815b24d2047480e879507f6283408186dd28621794a2582ad28ba0c0450891f52ada07dc8bc82f7043e1a3414e829f075a1dc4aa3800f293e107c35d864b237d283681e83e514192846508963921ab0f941e6501d82b6538c08186dd28625224934811d18162cbc4e689c909f241246af8c55189a3b548bc95ed0a36087c34694c49fa7090c1d0942a9fa346742cc8e709f0f02f47384f3dabd64072738c5bf099239c42634eeb85a61a5c769c64d0d7d39861fe8795207a39848364ebd803a005c08d4eb18852014a754c75f22b93a363b087ca9d0322443a94e7d8b7e1e54b0195e50922167a738c41d0a35398635995789c9b1a8c16b4e27843e1aec16b4d5f87b6578a61dc0f505a5056e0ad8c628e1f1c3c295832a98330f9435e95cf2069056e0ad8b7495db0c9c1c24a9d84860fcc828441f843e0a7c16b80ab083e444a388c471015514b6296871091830fbc9a983768e13152c2a687330861092628d8ed482b7538ca44815b07ca1f541dd83f9055a092454e821d15da230461683ef183241fc17c86c9048e0a2c82687089833538ca44815b07ca1f541dd8a9d043a2bb412488c1183230ea460c293118130eea7194890f4e08741fc90512a8a413461681170faa3aa4758957506d63bac740867127721daa60cc2cd07ca1f5417b828b29852bb63d383f9055a090c1d19295226e4144aa281b129792a76a4494e302b609241fc82ad05ae3934a4494e302b6092416b83e50faa0fe416f8a9d20a21a5ca0886e10d0e3aa47048e9f1dc63b1cb0c925c953b0bdcab948c19c1204ac6d4424987ca0b4412447a787f2186c31086e12b451c263ea870921c21dac3c44709a4d23ac40fc8a9d15da178c90642498faa047493e868f0a3651e20add4e307f2522415682490f260f3481e870920760b4c359821d104e056c83f8e2705f1056e93483f9055a1e4c1e696390d721acc35e903d023a045ca5e84950a3213e4b1f815b02ae18a4123868720a2504433888c10f4e167c2f18ea31d7e39f4769855b06e230ea460d2b91fa63cf47468fc91f4655dc46084551f0d209e1fc82ad04864a54192963520a11c2693483f9055a209c384907f05f2091c60c86b30dc1306615683f90f260f3460c90d50f61306675e926a8e13047441383f9055a1e4c1e692690e124144826832b001e055c0a99113283a40d43bd81c915b11c2693483f9055a1e4c1e69639207a04741238d5f2b061af435986b90a3213e488986290e123c2c02580470e1e39843d385511cba3b4460c8eb49cc34ae47e88f871ce2306629b833b1831209e1fc8793207a0ab41e6824307464a5419290512c7a58d2124c9cd04925224a7182ad20760fe44138e4da0fe0be434b8e27848e1b82413c7d52912538c15682d3043e40ec1fc811d104e146427c86bf1c4e1a5c09592db20a1209e15683f9040e0874a5e963f0faa087cb2086b520a2590c314815702a63982124d48929c609244134d5f8232045c1fc82ad043e087407d80272c7e5902413c9c9139a1f54a7183f929120ab4934811d104e357c83f82f90a3213e4826904b1c9a4f54091958325b70a246ed4d5f87f20474889851909f2003c10e8d5f25b6560a413d4e307f25224156904f01ea038c413907f05f2413412295c1004e440475ec15703e5209ea719489055a03d482787d507f252f4b1f964120a2590c0ab8153104e1a5ca0884bf0dc21a1c3388ee31dd63aa47408ec71d7a11544604827a9c60fe4a44905102321f54ac18e61104e0a5493ecee30df63b92413c7d524fa047483d876b0f121a3c14b851b09f2376c7388f3d1fa63e8c4138e8c9cc31a1c33886730f120a4c7548ec71dd636a473088271d01590e1fc8ced07995906156824705ee18a435a924aac7f1e5cb18c329079909261fc82ad04864a548288117139a092481d82d30d2e081c10f821d074658c2124c2ad252a046408b83f9048641441d1811d2c7a444c8279545209a58ec124563d843a00fc14d563b8c36188437042498746009c1928248ac73188c012832aac6f007400780faac6b5514a5e563385a6587414d56318eca56649bd562f82ae07da384c70924d657040079112ac5b1b243da55a18bae5682b15c72f2069582680e901302be5822b14c3d526a94126af39049263d589e2f1915cac4b) (ReplayFast.packedGroup 6 0x47b603891eca56f0fbc95b4b69832e2da28e0c071238141e62d39078ad470f7ca6694ff06c95a861f78bceaa8709dc12f8f388c87190caa1569f8ece15ca97fc5d325fe17aab4ed6732c92548e6e6845f1bb93c8e7a18e4305d2394a42ec1af10b939be1eb8e6e9b8b0eaca91483782da20da6dccdb91e4609a46e24db984fe36e26f9c89b0bd9364633d86288247048c6c8812b1be5523625f948cad370e042b9569984fa098c79c54f9a9f210bab3ad6731b9a59d46ee56978b32163c2a65695a33e07d2b49c3e10f615a46a1985eca5ff4bfc44c568f860e2ee2b46c3c107720d7ab45c01d001e03f2b44c4a11c0505560aa818cacf3081cb3c54db87ba0b54a6d82d8ad0f17243d85685ab2a444ab41c5a70b4a2e1a05dc0bb07995a061e3831f293939be1ed8bb69c3f39bc0eb8e1e906b003c1908175106951c61ef9470acff12844ef51eb8a4e47aa395c3230e5559f62318f80aac7558c13f82831a3959eea6681e8ace759cc7c484571f4959e610582d4acef59cc6e6967588aa374ab39c45d08c63de2b38c5a50b46312241bc52b106d59be581966d860e2c3ab35c5a50b462a02a21c5c920ba02dca2156698c86191c1af56678c8a10ca984c5a70b46315a1bbc3ef26120ddab32c1fd14cd598e5998c51019629ea832d0650f3d590695a8c28aaf716a42d285a3166953e602896409b930f74abd4da387c21ca43d84d8b9b4604d46c54dbfa9f236fc13582811b6d36fea7c8dbf04ce3722b30c3ab039d597e1ef94ff06c20d7c10394ccac97081cb25565d88620044314565b81d2009a8f5c32123d54a36326928c906f0c8441b5659a43a1542b2bc73f06bd2ce62d385a90b4a2ce2888cbdb161e506c529472b8e564442b2aca6f03fa2c9ab29ca3903fa2bdab28d47307fa467c0fb4b3d8b4e16a42d18b3cac9f0ee43e5564d87820572a5dc0472975592e104829aac933e847dd845d1bad591e325842ca91b192ca464d89808252ec0574123824604846c454a980de010c0565475808653d21a6c34d28e9501e5d18a67273e2c6a77dc063280d36c60de81f684f309e477d8db104ca09f4a544efb84f20a1413794a89b6336b41388eec84f336c477d826104f252a277dcf2904c637226d8cefb1de209b46d84dafac8e36bc132827d1b7936be6d782711ddd591e7868ddd04c63cfab22c5e72c87445c511564187ba012c02793f29b475904701812b1b45590609781331b1158fe1e383bd06c958f60d48574ac73169c2d28c4eac670f7ca58d03d29620f32af2d6392bca58cc5a5563997222d5c1888a529e870bac1738f42a83f03b4a0f563584d64a028d0c12b23413db679382e91ed90dce1f68372ac670c141838a38ac1f169c2d285a318cd58162c6815cabd7173c2ae548b802a522aaf2c30b060a291aaf1c5c32541574639295d0abab02840a355d38b82583aae0d20d03f556a690e935122921312a75d081039d39361ed880f200a508ca7580c11c99568639d958fa08a4d52a71c31d26895226042881d21e952062e181eaa38b0e8c12191c5252948361bf83cc82b7056ca404251abaa2dd20adc25107fa17940fb91f502b6563408194310f2a538ca4486dd05ea0f8c7ff903d079a0dfc0ab956b284e483430886beaa3b0ea4a8e5533843a54caac6c3fd0f2a0f9c81e958cab0703c473ec17703c90dfe1bf8e7c82b752040ad89c9139a445c12885e5201e040c8fa908b07fa50c4a44811d075a1d5cac1829b0546087c347946f0a3613e4a6a8d8b826204b46c5558384a2056c1fe85e503ee445c4e689c9033e47d404e94bd29c5365e38d81671b2d056e0ad825d29014f8e006958ea61f07040fb52dbaba6551a957c043015149f635c872d0f554846241851aa41b52f49fa50e18d62484273ec1570e1b1c34195425184a2318a413c5d902124b6a128c827291239f4128927c85930fbc3a695a122320dca128d4891cfa209c82e80df139227349dd92f9059205ac013933d0d664da432485c903560e9450687650c5209441c442c9a912209c73e933d20ba0b241f2879326d24be48709417079a0fe4a7150e18f260fd41e68325063e4ae49064e7d904e522420f8c4d0a060f943c890e1222e2cbc0e880cb0b6639f461683ef29c60fe49d185d90da2122c62d95a111da21943ec84a70a421a8c62a85c120d92b8e1e98ae2a09f0eb40e64e7da752403c082858b0b9a41b435186d128d644d4b104d5da5f205ac9f193a895c716bc957425384a651fc03b81c4942317042a4482798c2538c3c8811d0bb213e44138ae314225222571c82709f21b4408e948915c63ffc6364827a1c2209c6ae911695c752247ff8ae29abb0eb4a40482798c2538c73e85d929121e4408e84f91422209ca404a1187f24e8c62d89c9139a3ffc8429019189a146462a8c0b0b62122c6ae8521261e413a413d4e32912438427c89c9139a39f41fc93a30bb20ab408e8b2f024a56a49d48fd30486560c08b83bb1422209aad4c6d118b630b49a388ed11e240143f3901309c21c4c21c95071885560e0d38a9d1fa6090c1c4904b104e1d9434b961ea897171c0bb944aaaf30684b024e7da1c239f488b55778e6e4b7aabac2a92bfd530e0d680690399529e01f81c4a93f0f8ca5350e1a1c25202a1fc5c307c603c4a1f4dd984ca3762a49c3ef2b4151e6060905ca1c3)) (q (ReplayFast.packedGroup 6 0x5b4c12e800503e215ac14b82911e623d543f88ef68ad71dcc002856b0c0b44347d7456bada61dcc3b78e6508a200140f8910d2d7215ac12e92450c0a181c6f88db50fe300f4421460588a200c472a8feb1e924a1c86187f11e2e428c926456b84ba3e7c7988dd11efe430c9228f031c8e00bc943881d249907c63b9876f1cca5b4c002856b046e11447c98feb1f8a07c48868de71f5e467c92291e51ca907c612e82971e2e00f4926881b0dd218148cf8faf0cce017c72a813b0a2e146c0f896c88c0b3a541b590b28ad7097422884e52d72053414b8291233e3d247c98feb1e2e3a5401e836b00c6493440d86e921f608ec7f482e724f23952002d6d30ee600142b586051e91181e14b828b1b85181614890a92d9515ae3b980050ad65b2c22896d3052e0974732876f1fd63c5c19b863d2456084c94582bf1c62217c7f2456b8ee61dbc1778feb0fe611448cf8e952da609747328e990cd63c5c1039259214a14c430283391cee111c20487590ad622bc314460586d60e5441f86070dd218123f9ce650ee611448cf8e9506d65b4c12e8e99066e18f43f984330a620e54303c841107e230c3748606915f12442a047f3805242ca177c7731ae5001620484511d3219ac3b99257000a491445787f3078a0efc3cb83cb0f3232d4a0486292cba361c1038209096a0b6c67e8d130606360416182ef12c11fce22880050fe60014228866b281922be00292570ee622bc8548e14915f495c3b98e6508a200148cf8dff0ede38e465196d304ba0dac3f9802900a242cc70847f38ade3a643b7866b086610c425984ab0a823fd22b7c56b25a1001692b96d304ba399474c876f0ee600142b78297279a0b5c3f98e391c3a384471a8e15066e18f433382bf0426206c374928100be37dc09d830f148d1fce74c856f279a5b4c14b87730ede3994002825d0fe63d5477b8f51066e48ac10a47f38ade5b4c14b87730fe600d478b47f38ade478c24b9257279a5b4c14b82d70ee61dbc732825d0fe6210c7dc8ff30cce0b0c10a882b1036396c374813b25023ba416f812d27bd210e19b922b24991fceb6982970ee63c5a2b7c7730ede3a6473296d3000a495c12e8d931e920164718802b0ade20bc1c596d48adf364c3b992571c621dbc74c8e652da609740028f4900b21fcc2b783690ec245ac8d5823b0cc20b7c3738fb68fe700ac7a480591fd6114492c8f17249a208c1c593d28adf364c3b992571c6200ac3b78e991cca5b4c12e80051e9243ac255849700b23fac3358429108604ac04087f10fe61fe485190af249a3c5c1cc832d046a0ae49e3856f115e35cc74a92831ca915be02c8d4d1e6a15043e0904d0ed61b9c2b782df1d120dac11d48438ee61dbc7f596d31cca39dc02c802b04ba210c9e9c08102523b82421c33904ba210c3f950eb9fd6114421890a500523c5c9268823071600a402c8081023a145a6c9c7731bcd20ae02f93c70ff620aa10bd0eb22d5001692b825d08a20a448618f171fd6085c027843127a6125c6c9802f249a207c41187fb0716001402d8e312dab04ac0404005805e387409582bd000a02026c9cd8f1bda085415e8035103e42cc3fd8369278e364c84586f11bdd085e6f38faf1cee38c402d8216ada7114474c91a18cd61a4210bc12b042d3cd679a8e1d23423edab65cde71f5e116c7e25551aaa209b41308db4829b05347d751e580623d248f28e94ad73379c7c984611f89469e01790b2a21b379c22b8f92829b3e4c2298fc480130534004510980d202aa7fad007088d3dde0158269234d3dce02c826901053c8633391088e430cdc15f82128c0f1c84303923c9d331dcc3b787770c8e3a647908821215e3fac7b78f17066e0e62790c7730ede1ddc32386410c8a3a647c98f211eb73c3c7b58fe1007a4932790cf171d430afca00468d8c8a1dcc7c987731bce1dcc3bb868b135a3dbc74c868d0c8e1dbc01884571e2e3fac85983692d953a663b98e650c8e5ae2732c7770ee63dba707c4391ba5367619b8f8e93633a6475082631b3926b634686410c8e1a2c3b78773135a31145b6933d2852574c93e87ab0f522c9c6018c3f175a30f40b38211019e1ab4732910d1c1d26b634686450c82191c34587770ede19ac3b996d318065b543b0860d0c5626b4623904b0da23c8419b8ff4935b311c4d889ad1eb63ddc7b98efd0e2e1aa4352924f10a21f5c36686e11ee95b565b68c03184a0e447b756d39fca1aac9628bacada3203cb67c89b1ff95b362dc933aad973ebc8cf91891d2a0dac7a456c98b7217eab63c5b70a915b160af854ead87115c77f56c18b32163c2a456bf8b2617dab48c5d32d215af62df8548ad7714142848a7cad7309cc78b55cb802e572ab5bc0ef05ad5ace2db96b2ad6b1ab45a956b38a92164c2fd56b18b6e401a9f9c3dd04364fcab57c00d0016027ca7551a3a7821afc3cc91a2a5bf0c7c1ce92dead5b0fe42f291f503ee067ca5e56938e625a4ab55c5a9145d43863e695d321c250c23e2c3fb0f895aa61088f0aad4f19b4223524b8d62492a39cc6b70e721ec247ac791055223d439d5329a63e1c6c99456a587a6076aaa6c39f2a9953662d994d8aa0f0eb4a8353798b864de28b7c27d22dd49f61f2927caaf30e84abc5519874e5462a78c16f29e1517e15a945ea5930fc4964452d865214b22b6c0790ad9) (q (ReplayFast.packedGroup 6 0x260414a88b707163ddc458885b21f6461c32f91ab06d2132c16f8d331956325405b8d8322a6332c03886eb1a4e3c848be8555023a42c4041802d19791bae3cc87950dd5360e69987990f2a391c69b4cd193020a5463f88b70716132c018830f1ee531fe6c7825d24dd278e31887970f260d4c32887410a62106c82f926e852b01644c0825d21f60a546fb898109960b7c899429584ba016487d8e3913020bbc14a89e30ce235aa4f1c6fb00b243ec71c8c7f0ce6278a63fce390cfa4fec6be49e39c72132c16f8795237d267e1a8914093030bbc14a8d60872f38e43398d771302326c1678396930338e43398d7707960efc06082d927f61a2637b8d5085df02941518687040e191c68e8c7f0d1202943cc87971c7218a41778d2700620e6412e89810ee635324c0cd031a920224417838b20510bbe2cb83c50f2a0f242cd8d2d08ae0bbc1c289810d1e27a44cf874d0ae6278a4c0cd1107960f143478e1105f63614174898098ff360c0528207190e191c3438e3918fe34743cc87970c5231ec3cc87951b0e38346684d8788220e6268ec7990f2e102cb0949878cda0a8a344c6891a2a38e46c186871a391a2605282a3014a31f46c38d1708ae33fc1e583c50f2a081c32389870d1219a417d8d2105d22fa63688be8930f33fc3cc83cb0f2e0f143ca86291c220bec69082e90da2261a708c7952a8938361e583c50d920ba417d868f1301361e3cc8797040e102c6c18d1d0c8e584a6c1c0a50cfe0a8a685c4a1083133ae3cc8cd98f2a503a66bcd3f1a5a35ac3398e3899a31b846454cb988c6496a63acd6108ba3212464c74d1a4a34441b58cd68733321469f84571a590a4e67f8d21119243ea052c127014a11441cc919f0816383414982970f321e5c10387870ca229465288628986738e4528c67311bb1bd46b548b58dea355a1ccc0a507323832418c7630ae519862cb83c504750e661998d3f08b21bec6f843339a7e1154696423d8dea361a11dc13b03f1029614b80a5047608f46a0423b814a0a5c12e8e890dd20a4c68e82891a1208ec668885b0f2a019c333928122d63c8487d805f05be0da466c855522be35da11ec29705120a4c052840b04ba3a243748d1d1a1208ec66887990b3a165c2c88207066635dc33082e9047a0e641b688dd1af50e666bb864d072f1bc46ba4333889e30ca11dc7990f2a018c91e836b21f6195c11d88311aed029605281278b2e0f140fb40a584ba0a2468588b320d6029432b865f072e3852052c25d05120a4c7448d0b116a42bc37487970f2a049c65c9187047e46ac16f836919b2029433b85710ed5029642d825d0dd243ec8d5836919d608fc17082df230e16743cb85970b221e542cd8a5128261dac3388d4518ea429c6628f210baa02941cc80a706664adc6234a518f321e542aa844114a133ae3cb87951a4219c43b585550ae2110468b4cd986d20a4c68d825d1d121ba487d885b077e165c1e28591010e32cc6c28c3319d635247908555282633240f480a5014e028459394d503ae3282052c85b1e42155412e91ed014a2b4265cc2891a0d0e5e144840b00861e643cb85910b36081c71c86291a0219441118d0f23ce396c65c4127824e113c1cb80671a7d29467238d44872f0a24093879907960f143ca839720a60bea1cbc597078a294466c8ad1014a0e5c5114cd98b2e0f1405380a114de0e5e09694d51925049e12e82890526342c45a90af024e232412e85970f2a166c66c8d11072e360c0538add0e9a15cc56b4d83988e2b443a681a9188133660338d4906da0e5a528ccdd00ce3362464cd1700ce33fa093c2890526010c0938755078a23245288e1098670a4c20582970f321e5c1038673266618a2528c3c51192294437f8d1894a30db437f8d5a919301ac09d847101564e8c94847558b2e0f140fc412787920f141448293070a3a24374879907961e543aa82f9024e23248c382e90dd632c2464c7990f2a329c17586eb1a19049e12e823d17a2329c23880a51a0a049c52847558512097474486e90eaa08f4683475585121e643ca82df0eaa34441748d850dd719cc37547558512341c14482931d120ba416f83c9078a0e1403588c91866029c052840b0f321e5c3ca82070236522c2aa84430eaa18a437587030ca2360a619c28905260ba41e483c5070a041421b87951866176496488f10fce1bfc2704e8984ba0a244588d0b1c19396e0de81512405391e33886ea9c731e643cb82070812194c3144e0d852e3582418c2df0dd51a4e17486931061342e02187990f2e081c706840b1a16194c31486730df61bd437f8d7d27fa355a685c40b0f321e5c1038d0b0c52195c33991f11c3b1bd46994d0b8c9a194470e865f0df6342a70ec6fb23d235fa706ce0d1a7e210c6964e158cba197c6814e118dfe3412706c6fb0dfe37c26ffc6f51a8937de37f8d569be335949e68d4e9b27341c8c38cae9b1f18c43178d349b034964285869e9a27199c12f805f114e500267ece1b08aa386265ac2bf1c19328e32796b0935b522ca4749619c1204c46c748c389fe1aa483c48af8d5a1aac54248438c6211548a14347868e49fa420cd9904fa09c474b483f8da6432a40ec3d90d5641e23f9c9ad23411fc643a9022807300e431e82188c0f0afc13a94888ad70f7480f94c70dc907c6035804121790016732876f0ee6) (ReplayFast.packedGroup 6 0x19c46848d7b0e8e45aa4afc6fb1229253e7698d52922b015c61984151ac904e601685910b36330c9318549027123ee4ad8a50910b1bec6a841398272210e02b8d4e8f1b2e343548b84882f00dc68544158f321e4c76941399986015c61987990f26221424d81390c8e1afc6b24139893a126c016814b0f1a23ec5be8415082e245409c8c9b18ee016c42188b721e249b209cc02d2332347c6ba8139191124560168597078a07c40fb48fb80ae10dc23e478d805a498c02b843702961e4c1ca83510c9a1e346bf4885805a015c619895b02962dec21b87990f2e081c23e864714a11e3623e88de84a71bd464542418506322211ec6d11af90216135828119fd015e0a5808511f624541298d2d1a360a0468d8d6f18e618bc32e878d23d222cc45888b720d61ba442d838b047a015c6618c850482341c33c87990f2a1b8446e424180ce45ec1208f21199e0da42aa941280af1974018917500ae4f5c20c85210baa122c2d58884922b02146b78d6d0eda35ca47dc0851ade1dd46b948df97022df438d8b5e8fe7135441940859a5a094c042802d0b2e0f140fc87f3190a0a0ca0c4293870a09b487b40858526021421b814b005a1e546b08d2d1ad6120c02188df21a235b4381904b072a08cc661832d0fb9237e318814b0f321e5468d88df236e341a46fc06711bd1fce09d9474872b013492942938dea094e0428d6082730a1493a40858c8e04e4042850d13c61a143ca87990dc235ac10387970c521b4414940858272094c0428647005a1e643cb82070d0a18a42cb84370b361d0c2b983950ab6333c4aa826904fe341c1478d1a872b257c18b8914810b04e41298647029600b43cc8797040e1a14314910b002657e40428d370eee0e5468a4085806202143bb8d1b072b09fc4aa4085865a016c3f9825906d20e7c692827f072a465c04247f387960f14688826911f6384418782fb129d022613680888afb2474354890c85271e4c3ca89ff142e1aa46b2413982720a4c01686472336052c1e583c50f2a430c17d83530afa0c5c52a457d8f2a1b4c18b8a7e86a72e0c3698b588527094c0168647233604e40a5820719d21e643cb81311476242413486290cde343209cc02d0c8e466c129805b086e052c1df85910eaa04e40f583530cde19ac2be8d0d1b0a327c67482691eee2be43f781d70dd233140439255052515f63aa814b0f2a0c0e36a811517d1094e2cb83c5190a08ec0168c85008657e423d9475016202b40358597086e00b4323919b02960f2c1e2859b0fe6430c18183ab0afa094a45ac3cb077e22d2528c6850c51278e3cc87930d7d0d4e01692768297278c1a98e390cd619bc01695dd065a114492c814b14a249546b78c851a362364683435382960d4c1cc4c33805a16742c884c3233213025b4cd3f190a116c6a74a518b22166ca1d49e393c6052c1a98c751a81278e1a9814b190a267e22e8d3e916b04f416c466189a232c20a5c3c5029601a42cb838d80d607ea129c3c507920e341298cd309ae3292129c661194e32a41298cb28cc3198467f8d111a1a156c1b782eb17a9198626b8d211b0a094e133855b16d1052e0218353005a052c22880ad0812198445a414b88a200b402180ad079616740a5899f27e204ec05f414b805a010c22880af015a0d4c3cc83cb0b3a1e5c1df8597078a16441e4859b040e009c0a5899f27e204ec3758d8902ba07040d095b72b12564c16c862904a64f341998d3f1ac232646968caf1a36341c3348f43006e02d413382032359267e228802d008602bc1a985910b3622d4aee930524b1260669f8d6108b237c245acd2d1a7e114c6a746eb805a0f2c1df822d0466193416c4689805a52a405283cb077e34bc90e8e39214a19cc0778d7705b24f34344435386a602943758d2f072f0294016839724391bae1a98c3319d6387233dc8cf05b10d4e1a9867b040e1e5c3cc840b14a119ee1a9846308a248c40378c8486a73584052c2070c8e3472016c02d0516029433d8d4106a637fa02bc057197119ee016828b040e18b4326867b0f321e546b086fb0dea1b846be462d8f321e5c2058d9085df1e5437040a5814a0bbc016828b190e1e643ca86f5236e322a265cc5f0db62f7a177c2ef005a0a2c6b043538f321e548db42ef805a09743cc87970cba117417784090ca6441c1a987990f26458437f86f51aae50146be435384ba117445b838b000204c467142ef84ba50641778d350ca200b43cb87950df634c437a8d332a8a4f52177c45d0cba097417791e9116e0e2c000813119b50bbe12e845d00b6469445b838b197100b6683802d014a321211ec45523cd020e3cc87930dfe1bec6419405191100b61778981005a1ba4458808308ba08f44c0825d22860a563178d6c847b1dec6b94083805a1ba4458882920d62604177825d047a0a540418e38847b08f414ac2951b1e49bc23186f519ad0a563cb879306a619443a085310ef634e4318846322e908f627284cb047a0a52265c4cb047b1dec11e44cb8cbe132ca9c93f88997132c23486fb1a85132e32983cb077e16442cd9259119e153416c899e81071bfc69d8673116900b602c898104ba00b4231845d010508f611e8ceb1a990a56316862f1afe35649fd8d46810743ec66b402d93020bbc12e8295005a1dec69c803113c500b64c0829518fe334402c825d05de))))) (q (q (q (ReplayFast.packedGroup 6 0x184435f86a91db11bae30f8619267627a437086d119d21a262ef902c8cc3102420785b70cc2152c33dc71302be537a330c409081e5b1a32ec817285d195e3ca85dd20591946204840f101e4014a59901302be1c4c2a846078a7e16e42e889e48a87102475b453f881a10249d984c30d46134e0608481a9f6490a20dc40d0812103c2df85492ab2130c38986a301821e8a20cc5992ab1105e01f949a882b18e430343978d2e1a6c17f43958c164f421c6c11f01010d4e1a9865d023a04f409d8e191c8a02d41c6828911d63cb21c6c13d1c3204ec72284d71f1a02d432e8043023a0e340478e451a5a47d4475904b1e5a19d4912438d9c8a23ac796867500da54f405781a723610d4e37f8f8085df0704aa342939d3609d46d2424187b21aac2d387a0829718dc20b41399dae3b2422c8ec08267149cb2640a58f821b82041c4b50c9210b42a1853f0f4a468c2f9851280af00f420d403b857e09cc87a402d80ae353c016803b243a0f2c1df80a5005a00ecaee8737005a00ecaee921d0106194c1ca85910b3615346c092590d3e1434a4f87930f2a1f541d5964319d9020e01d802d243a0f2c1df8083014b1a7c25b93ec810700ec041847708ea558c71c80a50cf219c401695dd077e0f241b0818107960f1417d802d1ad61e5455140a58076020c23a802d21725772041c02d00760efc329921d07964fe433d4059888615ca02bc6ff00ae00ec02c84791ac1016602b8133007638e401695dd00a2496402c80830272060405780691086029209cc3bf07921cdc1b04059807649648528057005a194c2cd90d100b104ce01d841108da1a2202bc057007638e437f83970107350433486f71a89015e3cc803b08121e5c3298083220e38e433786ff00ad020e01d8e390ca604cc04186f7190e19a464541338dfa1bfc37b8d6b007638e432b814b005a1e543348d751a12466464d802b22ae0902052c4d30cc101661ca919c80af13446bb403b80ae139402c807d007602940998487211d04ce09c803b014a016402b814b0df234bc68480310c6e126c0998353083104e6177803b014a35d437f80568077016403e805709ca30cc01d814b005a349c09c8d4109020e346a19199192e1274149438d8076349c09c8d4100ae139402c807d090230cc0a5802d09360a4e1418b7a8273016401d8d2700fa015c2728c3302961e643cb82070c8e0bbc6a1849b0dde3514334862908fe277a02cc03b00b2029402b84e518661bf420a8d4280b3015c01d80591a820bbc37c8d4280b3016409c829305de1e6466c8d7c85df015c2728c3308290a4e379805682730164205805709ca30cc0a5802d0f320f2c3cb83c5040e35d46978c872332193464d862d0c5212746848673025e35dc17d82e917ce295c0518abc80b3358437c80578076015c02c86a3071a0a4c1778d410272321a177c0a5190211ec94788b505dd0a4e1c68057007619446a082930efe3532149c03b05261a1401d80590f321e5437886e11a890a4e68b8647029600b43cc8797040e0a4c314827f12ad0a4e68b83c5079219ac3378d490526340a328c0a5071a33ac6bb80570de201621c6c0570df60162177c043005a165c1e294f5071a02b209cc02d0b2e0f1409c4059807600b41778d271a86466464b803700b235046ff802d0ca2320494682b92332325c01b80591a8218c40a58415092e4ffc42a906b0ff622cc9e38cad2062340c135926e8ca300b48cc8c97006e01646a0814b0f321e5409586f51a8a10548db84971a064ffc1a9c8531ee501660169199192e19340a587990f2e1e5410389e306a6320409580591a0619bc86186290a1a551448f86d11a89016609587990f2a09a402c8f730fde1ba487d93db1a890d4e0a5802d07960f143ca847b2396466c6818d4505f60d4c1338d4d0efe345a177c0a504763582120c269025601649238f7284771e643ca940f11b904e6238823b2951015e3cc87931866253c01d8d3b014a221201dc057007604e412082ef1aa21d1c6ac878d029600b48cc864d05060a041358c831a3234140219177072a1bac6ad865119811e3612080571aa60bbc442474785060a0464190d11a310bbe02b8c330c8e278c12080571aa60bbc3788d5685df1e6433482ee84831e643ca878d27b6015c619841504821bf46ba424180ae30cc20a878d007600b41e583bf0f2a210c3a380c105b20904021904b0461090637c824090871e641e583c50f2a1b84373867505f11d1e01d8057086e00b48188843009223ec141874718f523ee135803a8e8f01a409b8746908709ac649478d89a2015c61984150dfa35f2328c32d29ad04e602b8c330f321e4c3288d2f0c8e04e43288d2f00ae34a43cc87950dde4f6c699474788fa02b2328c0571a5200ec01684d109a634cc655903104d6340209cc6bf1a6100ee02b803b18661e643c981391da634c209cc057007634a409c86f91a5d04e63238057007634a43cc8797040e1bbc69986691c2218a201dc0571866052c01687990f2e081c48a803b0c8e210c24d88fb16f500ee48a813902be015c619802d0b221e4c2cd803b0ca215443a386f91ab214dc3c647479aa235e424d8537170900ee48a8637027200ec02b8c330806052c01687990f2e1e4c3ca820712be354424d8b8712b625645c484190d4a18a442886ef0cae1ba46bb87d7220e) (ReplayFast.packedGroup 6 0x1a447d2400788160a2c78284091ef200f4009801b0062114405780ad023a186422f8fa127e204ec70d8ec11c920af492e80b51036207c37487fb230e034479981d704b2095c736836905be06f40038e868517114430c86110d220a2a365c40b0812201a145c013003600c422880af015a047430c840b081202249f8813b0516115467e8eff1c8a00d405a82bd24ba206c40f86e90ff6461c0688f2d2532096412b81bd06d20b7c0038e828517186400d84091f123c347148e4f057a344c79f93a904b108d678682bf1fa9066e15e8e2a811302247c084551f75022622c84531f1100c622886190c22102c20486cb2ce61a44204840b0d9659cc45488f911ee1de43b980310f660224145819b046a0cdc7d584571f1d08d6365840b08125b0c782419b91ee00c43e689d5006210fc45a885109ca169c0cd88e510ea17a42e789c6833722d4204840b0d9659cc22888a911f223dc3bc877300621ecc0448851051621544c78241297e25ac81994250976144a044c6cb0816102411a8fad1f563ccc381808906da19940cd423588ae3e447c78f2d0cc61c0c044836d03373a0441640318812102c365967308a223dc3bc885110aa00c43e085128063102420586cb2ce623dc3b98779115223e445a825d10aa0e6400d80130faa1e6c018823508ae3eb47d5870303363c149138f3306da267211ac40908161b2cb39885109ca0e6400d80131ef23e447c7870303363bfc91388d91e5a0ce41b688cd134a173c2ab85a321b246bc29d419b805e493431e83371042231438f40318812102c365967308a223dc3b98779115223e412e885110aa0e641b480311f1e066c8d38efe833710247c78611004a006c009922711b20cb419c82351cd640d40c992e90a3900c61b4840908161b2cb3988f70ee61de445488f904ba0e6400d80130062115c7d68fab21663c149138f330336022246ccf9111b23cb247cc6cb081610247af84571eb123de204840b0c0922d642a89cc9153102420586cb2ce61dfc30246cb881610243659677116a3772442c409081e2842365c40b1c1e271c30c840b1bc6374c442861f081e23dc6f285730bc21b846f087030cc618ec1ff86d111f21b2c45448f78812102cb3b80051bb922d63bc8604910b10246e6443f8bc210fa10bc36d042d216621c84ca90ab1024205839910a21e3430248539d6e3b0422b8da490a3102c20488511b9a374c2298dd690a3102c204885108b611847bc4851881610247c084571f41210e3a188ca8fdf102c207969e8a87041c3cd861f0c22150c3f785b90b7a1afc4a486a909d63b323f7c54322291bae3688ece8a871bac2a18107128a16f432b89e90c3e18643f7878d0dc255ca3f7c6eb0a86041c4a285bd0cae27a43d1c61f0c321e8a375c1070c3e186428586eb129216f432b868913fe1e8e37086d119d11bae3cd850b0c3e184435f86a91dca339c3c645438a861e8c2058cdd08aa1bac67247a39dc21e3420586eb02711e36206840f0be617d42cf46f388121bca083c4091d6e041c375878d08aa3b5a3c6c40b1d811bae2058ec10dd63b82377c8a724991bae2a1845708a2186430880050ef21dfc6d28edd1dbe3ab4331869104ba0a5c1488e9b1d4a00f4033836d28ca4932267c5b52616490a20dc8bf0e01041e2678107083614fc50290490f1a1bac205840908fe028c49b46eb820e14fc20d8a0520921e342a184cf07b616d40ea81d10f361e3c30f8611004a006c00980210a1a27cc2e586bf09164d5435488db11ca339c3f4902d29661734367c5331065198628891148a7f14fc3308ec90bea3b82330cce30d11106e330841a8ca30fe40fb441b8ca2041c20d87a28ca31024207907d0cf61f0220dc409020e14fc26783db0b6a1e6c30f86190c22009400d80130c46008420d850d13e61afc24593550d52238c47288690fd2129ca5993c30182057c4b9854f0e6e24dc3a3923705ad106e08385310a7e1e6c30f86110ca2106c35f86a91f7910fe205840f27d1052e051847e820f14fc2da8ffb0fde1bac2a1853f099e0ffc2048899113641bc40790050dde52cca1190132486057c060814b0e261a8c42888592b72131447b850d1222514435280c30ba225c4083871713264fcc18b895c820f18ec3ee87d72bfa1b3c083843f09c11fbe2a187ef1136203c80294230942490a3f7c53f0b6a3fea375c53f0b6a1bac2f685cd0fdd1bae2a1840911361bbc37589ec8fdf102c20785ed0b9e174c4f893e913fd1e8e012801b002600843d189f28f8316fcae647478816102434780a709051bce696902c8a7f14fc2674651940a106c4fb453f89ea139437989370ca216e429f46518f36187c30886bf07b6194440b88e726aa24ca328d4230182194449946f389ca102420584f508fe028c379853f0b721e34824841b14091bce0ea879b0c3e184400980210d7e03ec37986518ca21d1a3d1cd5f12311e3648c9269132d1d1e2048747093f127c75d474788123802379c4f912191bae407900528ce52ca303c68f0151133e30384cf13c1194624e849b0901133e20584091d6e3b04267889b101e40143289423248616fcb3f44cf8dd627942da85ef099e17aa303c6eb13ca16d40ea879b081214c475b8ce30dde226c2f785eb09ca173430385cb20591bbe4079005296614dc80946eb8dd616e44ef879b0c3e)) (q (ReplayFast.packedGroup 6 0x3e142508e23227203ec051893a815f44542058409010e11fc01b861f0c2216e435f80af014624cc35484eb1f7902be3478955062e241a018c0310c3e1864370891f0afa08f201bc007136602bc30f86110816004c204802108fa142c0a686bf120e26e44ea86a9031a1e5432b878d0b7a03ec01b8942831b187c30c86e113ba1b447f88d7d0f1905362dd87930d1102be2058409010e144423e40898f1a3b9a043c0071365019e3a0878a80bf1aa4355896c80770efc3c64037819638d2018c50b0a1e2422012c27704be3cfa004c5db0ae9001e05784090062001c0048089052200dc79680670532009414b86cb04ba102c0a684090ef21dcc7c78f91066e235a01bc409015e0024003803101120a6401282970d960a4412e840b08a600f479b8067029a00143bc8fc3031a3f02012cf5908a63d92004c037000e00c400482971e2e02bc02f8067006e00c400380090522009412e845108123e4c7f28d731d4200ec40d8e550dd204ec87d86231fd1017e01b8031000e00241488f48806f00243b98779000e00c414c8291052e0094057825d081200dc33380670402021c41490a300be3bfc7ac8f8f0c721c8202fc00704ba00c40048291053211443b980af004a0a5c3bc80370cce017c03380871052428c204820107fe18dc7508cf51c7e3be47898f1502761c0c1b686230d263c42043c61f0c3243ec11f82df0406021c3728f6c8407187c30c86e51fcd08067c58f0f1fc63dac7f0803d031b1bbc043405f815e001c012803100120a5c14882990ef21dcc01b866704ba102402f8829214606347ad8f8a831b02bc00380250062002414b829105321de43b980370cce097402f88292146102426b818d0c720afc109803b1b3a3d620c6c0af000e00940188009052e0a4414c86190ef21dcc01b866704ba017c41688910c3e3be47898f1506da3c4438187530f661b8201dc2bf1a2500de1ff84091e5a3c9c7778f411e8a3d1c100863f007a00ec19b87030cc6206c41087d7118a1a9438f400988120094057800908aa1bec7c54009801202bc727803709ae3f5a01bc0251faa002472784091f1202bc003825d0062114430f86190dc21b9416f818d023a04f47148203006e0b042508f3f0cce20aa101c25d05123c3411a94010632207a0c6c5170a3616e432b4009831a00c409d820308a200247ee42578eda040a0c6c01b006204ec010811b015e1154018813b04061024228818d1f1a0bdc311418d804a102405784550dda3e2a068c3f9274500960188451004a04f425d818c814b162c0f4402581a212e4228840d081e0d4c2cf86270516103406884b9081e095c1a9859f0c3e18640128fd70bca1b82012c0d1006204ec00380a1023a0a2c20684b9081e0d4c2cf8497015e097430f8619004a006c204829705220a6437986031c5a384c70b9205014a1b848e28e2f0bc206ec1b687c1134d180e05a84090c063bbc33388ea8c0700d415e93c70ffa208c87a94010c0620ac79646f39c8a394c6fa8e3f1c86481491f82df2c310a2e12b80af000e097401884090de604ec14582970522135c7228df51c7e390c91f806727b90a2e14580ae8de7103406884b9081e0d4c379859e8f8338bc2ad8dfc8f7f1f5477046f388a2189e2ef851a86a7187c3088793077e0f2c01682d30d81095e06884b9015e1154379861f0c32102437a8f8d0dc21efc7c940d181a2095a145c4d71c9d095e228818c8407102c20483331ac1063630889e3051503460578007006210240c680d11d6e3a6c22a82971dad03460c6861f0c221afc36192e90406034478b4203800e00c405080af04ba00940098409052e086c0c5820308aa0d4a101ce291ce6075c491418d8c3e184436186bf07ca083c16983c3006204ec228913d0a25034630f86110d7e1e4c228878d0a2502be003825d0062187c308840b004a004c2048f79015e3ccc146828905223d7c7828fa5007a117c7d08257103e1fec101811d014204ec09e8ec11c92386c37d80b5057a4f1c7d78fa701a2125c0ea81d70d7e39b43d288850319080e0188007081602bc79982911f4a10241018f78851714743c692d884af102c2048f790c7e00f4009802124ba22b401d8e1b0572189a057c40b08123de412b8f05007a001c12e8031015e3e8422f8fa505323d7c7d780050ef20a2a313c13d01fa12ec7d340af8816001c01880af1f4a0a647af82571e0a09743e08fae8c47189c30f86190c22009400d80130c46008428d851702361b842dc82f52a211f0620584091ef200f43bc877305173eac7d6836d216502be20582571e0a00c422880af027604f47248e1b230e229c92e4257881610247bc800704ba00c414b8fa508be197c7d0828b023a04ec09e82568517102c2048f79000e00c414b8fa50407117c7d08451015f102c69f8faf00131e3428d400788a218643088691000e00b4009801b08a200c405686190c221024912828b00123e24796826b06a5002601880130036114405684090516022409d93f1000e00b43088619244a02bc119832d023a0ffc22a8f3f1c52393c10180670cce1f041338f69038243441a88e8f1fb239cc29b80088f8348ec727428b8026001c016801b0c221864204840b244a00c422880ad023a3de47d28f3308be09ac32f8fa127e204ec12bce1b24763922003c4510c321844205828b000e) (q (ReplayFast.packedGroup 6 0x19bc148953c86071a1c8ca4253805a33ec19a8cc880fb01f448e8d6080fb094c03e823b133d01f6181802d123a094c03e829f10b62db2129c303123e1274675825307960f1467582fb024e1d540e0806f2119127648f849d190a139437d8df106651276181891f1ae6216c0168597078a1dec3ba82950d0622cc45890a30dd212746468d1119f635248c3963524ba32cc16f8ca10276535224ec85b093a321242dc02d04ee09ac677449d8b36165c2b9802d0d0622cc45890a30dd212746798d0324ba461c8a98c97195a333409e803f00d20704055449d90b61ba445c8d071b26333c09d81c123d90c0e24e8c85211e267c1e2859719c607dc1bc81f9211604c44998795075a35ac1818a24926f122c2674933893a338c2cb83c512660de40fb4933925e165c1e29189190a04c44cf81f9147604549ae492f805a09dc1418c78893b165c1e281f700da0a341e583c506f2070424e4683a4de1a0c32d8d10924732142328d4e857f0afc6b249078b22166c8e94885910a354a15ec02d057a241c67b42bd857e0af464e479d805a0f2c1df82d310be1e7248fc91d1ac21bfc6a7491d8efe35ca483c2c1192120ae64586f119111fce36a8be8893b02c424e947e8f83010403581bd01551d1e27b8ffa8d1b148c2a44637800e0b6416a80b7212d18661e383bd06b91846028921d245e488a2acc66b0d1a1a4226ac00701ba596a207c00701ca4552205c0070c9a4f52204c4091b4e09a47534409850609ac6cd4299873a48d2043d33111e5001e49780870e8e2554003861906260c344b5891112fd008699692f8803704549d4401390f6219a003c007120e24bc00d8409081e008430889dd002627349bc85d30c6e270414c85a3138e17a444c88e9256a26749d481a70236041c3a186cb062e2552083c5d70f2214842d185e9113223a444087b70f6a15741da87f2800f250c00387c11055001e00989cd020e18444a181d1120e16a44ee85d30a1217b444c88e90f261e44003902d0bc6271c95a899d08163b0430c8edb125e069c73f84d50ab1041e0838942923323a496449158a1217ba488c11507f241fa486c3f9255124262e988fb8a0a23e601b873a91ef178c3fd47c38bba1f0a47ac5d30e7523ae1f8883e91b303ac16940af8ba602ba46bd52f04c609f47a748cda07e09cc13b825f1e5122d61f888f4915b07042bc48a98fc61e82453c3f10db604249634891805a33d2442c02d057e3c2a3cec3cb0f3921fe822933890ab00b416948519dda09a46d6482b80262732411c11529c1207e43a90d8900f3c741358ef68ffb0fbc86547ef9ba21fbc6ea47fb822a46d224ec1152b25126e24e849b1c0d1fbe22a8dea8faf3ffc28c47c183fa241a3d1ceb52d123b323cec02d05a91e369c593888ea70ec49aa472187621e8230fc02d07960efc16a46198c3e186430886e08de7028c28946ef822a47d2365c3a326f518460038610807700ec081469389fe5aea344c8990bd115662ac920e8ccf21a444f46578872136231fc86f0bd118e62c5855086030ff41804107820e275231bc4f7120d189e1fa81a72491188e39b94568943507c97484a08c231e54ab042998816103c14c405fa3ea017c081460384860e8c14e457dabce21fc29e45438656580229fc4eb2655135e2098eb48973171c07681ec89431b0c99e449987ce07b221fc3fd274510362e3936487ff1cc41f0836086a7115c6d3431987fa523a14cc5e32c790a2e05181ce847f509c0e9423d8ba208d627488aa84070ea410d83628403555c4d841e391360636802931e829b0fdcaa64089875602220a5c7d50f0902be28085ec811305e4a92405f822a1b92003c013139a001c4ea85c5137213fc2e489430b8227042d0805f138e173c29085e9113602243e689dd09164eda044c5a10026273400389d50b8a26e427f85cf0bd222642e089c10a4217244a181d11ae24c7202fc013139a001c4ea85c5137213fc2d0858b0816103c21f85730fde27743a1899d0ba60fbc3db8037a19217a2003c007006d00ee3b99472800f004c4e680071366102c20485c71286041c0fe8907125e14340a54037806e004c4e6879b0f1e168430f8611081226e435f86a91f16358c7f287d5087e271c2e785e91132226c802879d2486250c2e189c10a4214dc4198e750932078c7154037802613d44e64031852e08ca009c14d0062438c01896cd0026144404340138062187c30886bf00261e543c68fe4802700dc28b847b002600c401d802101f61e54003857d0f1a02bc704805f011227ea02fc6a900bd02be2be8013004203ec4b0812d0af9022629f894880bf032c4a6403b8b7a195a018c61f0c321b8401b8007015e00c44f38a1708f61444368891d0076017c09887a30111017e645878c80773b9c0988dee8063150c30f8611031a1afc05786190dc200dc0038031002600842de85f500761b447f886a913be11ec2888def0afa03ec0948e36807717d44f489ff08f614443548ded0262247a018c5df0a86187c308818d0d7e02bc30c86e1006e001c206840f0bf6167c01d805f13d227fc23d85110d523224098803080bf00b41e586d11afa0b5402f418d815e187c30c86e1000e103420785b90a1627a436885df1ad6167a057d13b015e285c368840b0812021c23f861f0c321b84308801300421afc4fd84eb1f96) (ReplayFast.packedGroup 6 0x2dfe1d1868f0f0d2df628585f696f71f4ca234999872226625b4c1af23092d9e47992f696bf1f4c9714b5b8e5e401a5acc7d30b76511a5a8c5e11d512d363c983e720792d1e2859138968b029caa54af989d64b8255ec09d043a0a6a551c8b323e9293633691a89493090c85b48af915e29243548a4c94ff146428d847509911d9617f876505f1295616187070cd211f2528c2ff2b4622ca512c015001603ea50bc623214a3712508c2892a79278e00a800b13c5281635e946293ff177c4b049fb87f244f24fbc5d509e627ce21c84e093e30ad492549ed87f204540f943198bca0c624f4c3f91361279e2088437090527963e985fa93c7177c48c811103e927860fc956d0fe525c62e7897093bf14ac0d9857689a3007400b8954899b1e4426684d10fb223b43da47e38ba6168c3f1931e88170ab420549dd855a41fc205c2f92076102c16949d58872157a4e6c6a321ad271e40790052c1127062a693d90a9126e62ef88929367104c25149b18bbe44f400381f6934f161c2af49a5901e4014a5990250f3d1f1e05081ce832b17742dd87c7032a1f224cfc5bd26b515f62d781670af91dde16382cd079919ae33586910eee0a6a049c09f0126009a3d6c7ad0b161f1c81e879c933b02dc0238006932f07e4394c3b903d5185630a839f063e185c3058728932716ec2ef83e703d24a4c9dd913d03ee02dc003498f87ca283493e906d0d660b0a0cac67120da1a5c0ca49818ec250f24bfc669231d25ce03a84488e0f1a5c33982c2871b1c1c85f874080ab0154015838c92e3168c2f5496d8f2a0ff4817496b8a42173c2af49618b72143c2fe48b9a08e4aaa0d5c1a10356135242bc8b90ab6215a4afc04b291a10d432787b0800f001c804495d800e43824adc0072d59256600396ae92af001cb3d4955800e597a4a7c0072d4525360038da29293001ca7f4945800e53aa4a1c007296124ee00396329267001ca5d4923800e533248fc0072ba1247600395989233001c8e147af800e1eba483c0071ab9237e003946e91bb001caf64895800e2252467c007225d232600392c09167001ca5e48a9800e482a442c007298120ae00390189037001ca9347f3800e51023cec00722f11d9600393d48eab001c9804729800e513a341c0070ec9196600393b88c67001c8404629800e1ca21ccc00721050e0e00393168673001c9764333800e4702181c007221d065600381948587001c3144027800e009a15fd09d0c2a1252148c06b00d207d2018c043006108ee2d385d3115108d629082138b5a4ca20f8c5d304690216022842e8107196c32c8d8480fb246446d405780ae0214148807d005a16742cb85910b3633d468d863304f607c469f91431166428c8768cc3239e35b41cc924d042600d464c885f057d015e0428083052201f4696908f005a33d468d827b0c661e5c3c98d3f00ba450c1968399116641ac8518057249e500429887410c921ab46b241f1a11e020a042c083052202141488083211e19fc69f8c750df62602042d08f0665020e148867f00fa35cc016808503e20a8411d89231a0e346c1818c85005a0f2c2ce83bf0b2e16441e4859b08c633d46b68d2d0c9e473c04188cf06ba330c6b282db19320cd41618b46860700b433f82a1190a00b41e483bf0e260d7c042845d19ea34fc0178399249a0c0c40d919f0dd245ec6674253896a4a6a11dc2910cfe01f401681f1054202145b641f1852219fc03e8d73005a021414e823b16da0f141e481f1070600b433f829d010a165c2cd825306720e16952857486730f241e283830f2e1e543b5867111b9094e33f87870b36165c2bb80450f3a19fc0168799077e1e4c1e491cf2b4e0d7448391cd1a36094c15e84b7110a0afc84842538f2a2d245aa8b51168e1d34129423b80fa35cc14881f1005a19fc14e808506721db41c2823b06650e163ca8b83078a0f241c18b670b2e166c2bb88c916fd0ce603e83c5079235cc14881f1070600b433f829d010a0efc2c887930b360d7c2a4833916ce237c6918d0f06d6335219cc07d052219fc199806f0d0507c6016867f053a02141df83c903e20d743aa87f306722d7c199919f07091fce01683cb077e1e4c3cb83c903e20d742cd85910eaa152c3a0864905aa182c03585970f2a1f542fc93f1213a0af41998b4c8eab07c403585970b221e4c3ca8045120e02b497e87d48d0746f43c343998eaa346a1c2c3c9005a0efc1af889106070f241e283851a36341c6b7826116b50a466b082910f2e35cc03e891d0ef200b43cc83cb077e0c0c1cc864105aa00b43418d1b19ea0afc3aa8b468d0700b448f8c7d04e631e21ccc7970f320c0c1cc861b0d210e6600387970f320c0c8cd87931a3a18a433783990f3a1a0c3ce83cb078a19bc17d87970f320c0c3ca882b0fe62da492b82bd123e2d545a286d31ad5247e016827504fe33c23f9c66f07960f1417d87970f320c0c9f386d51ad50e661e583c523360bec3ca83990fe635aa181c0072c960c0a48ec02d077e0f2448e42919ac201f46b9802d077e0f24148891d8ef20d7a148cd7300fa3584093877300d6247444883c50f2a303c2cb83c90b36427c2b98c091a3635bc139874d16ba2ff41489614923b1de442dc02d1a3633d43aac3371ad90ce6016875519e233e419c8cb68eab331c19b833b19751a0e32086c0893b)))) (q (q (ReplayFast.packedGroup 6 0x6400f81031932046c9924cb187f204ba657c91f195b170c1cc900699574624b4d4ca98b8a1ec2653c7d323f9119e340807f08cd32961128948993f046408b8027123a5072648c2a300860a72646c62f1df5029605281f6990f187436140bb80e202ea63cd0a321d902ee08d81ef01751d6e2909270864f1d6c193838698ef16bc0b3853c98eb3a64af440058f0a00143c54c7387ce5a1a394c1f503e6162c3944c33801e002c0dd4b8d808649024eec15f03bd092e1f982ad05f2092c3c983e513ba57ec1c149dd87ca1e4c1f982ad217627725b4d6d12bcd1dde016877692db17944b64b5b8b6e32325a9c3a516d12d362e08b5a93bf178c4ef4993969a264a268c00f09a11a362db868c8e73171439c4039867600e21e5c3c3079526063e889808063191c018462d841218b2555c6b528d12766ab694b6937b1e4ca8d48c9a42623223f6c5d90fd926d61e8957493330f4c79e498ba91655024b3c5d7256d255eb2394f892a30f7c4ab492987825a021a0c3db068124862ea94ee90370e7c40d48d98bca5942321c6410c850d36016834c910b0eacabb485f87ca39821e5c3cb1109184e3e692b8890305eca4f432f8a9e217c24c42d18b4e16a457e85a3171a5a0c1688a3f286e2aaa172d167066647d2168c5a72d0616a457e8fff062a2d4a106c5270a9506566e2921d0c45017e3e7819480470f9435e92d48023259c008805f0046259c106897b190e1e9a106c3dd12f625446398625193e240a02fc9670412082c103820d05a21b8c49f81d1002231e44e883cf07ba1e3c2da898b00be0b5c06080ef136a31dc35488db11ca3d4478f87e905c20b940ef832f108d017e0088c7907ba2744103820b0dc624fc351924311b623a431289c900be23d44ec420d841a0b4616f82d0841b004463c83dd0c4a004463c82df090224aa008c20b041a004409744818c42186c104820707ca0f743ea86e517d23244aaf947312a6266473288cc85a330cc481412f8f264352011c12f125625ec619830d0046240a097c9670416081c495812f0dc624fc168892901de27441698e4d0b6a0f7444d8ffd0c4a2722168c9210c42184c105820705a20b4c1f286be85a3081c10586e3127e2484351820d01820b4424089d10f262362490c20704161b8c49f967905ae40041f280c101de2744a11881711ce31da097c20b040e240c63a89d1025e59e480083e3127e39342da889b0c4a1d1c4e4412f92061a8c63a89d10c42184c104820b040e1afc18b895312420b4c1dc83e305f624fc3648e4d248622f447287e9284604bc380867f075a588a490c0c101ee120449f48d980220f32403c3fb07991b8e1f188d8894327241d486248023004464b826b9256008e5f4895280230ee4135892b0c36097430986e325721a442508c97041a081c05189bd00221cc41d5835e8023004401189208dc70824403825f04ee3d3a135c7cd194a325c310861b040e1dfc4a886e3194e097c1358c991e35329e310861b0dc60824653827719323d32653c6210c361b8c10482071dea1bd47784ca58772325c104820d040e23343bc835f0c36184c12e82070412233434883f513323294051892a994b0824103885190a2097c13a8db680bf188430d805e9243064c49044a1992e188430984a089af13f426b4c97920631d664b8c751699325e08e8c9699431cc481a4c9f939204749c64c9d8b524e5a64dc3d3283526664cc898a992f004400f8c9712c224a407d4c9992f61b4c4ec4c978416081c4b083e505a520fe284883e992b16ec88a457d8a4215f2524c39b1491324e2d387469923082410683a52855320e4a88c82991b176c2fb49518412082c1fc89509917174c3dc4c878f2a0ff481e44998b9212624b0c9611205320e4bd830912cd320618e88b498ff4d2c1204c7d91da4b224d7c4730ae5254608a82f8927b3bbc1358f0c900f0824103880692531af41f29678924324a4490898b0efa24ac1048207075a25446d7893c92a3059c4a84921924224a44958951935e365410482071cc6098c7334929839e24aa490c921039e24841d689511316082410389291b5e1dfc78b49298676378c1318f4492432484494495192a2059c49e492182ce248263dc4310a9531e631086130416081cb3c940305a52e262dc850f222918964958b89062e189263bc98b2c5226d2420c8411b323a9c1318e9c98eb0fe46194b899712254a639c6210c263ffc1f186bf2cf12e26312811d171230ce187897a97130eb4b2587a7014e1f449b04961862a259a312c9030c4a25844d7c3ad12a525863128b8912a518964818b5913a2186c3098011003231cc4c589610c4a14442ff877f090a121c300914b20f518965ac89d11316258412e861b0c26004400c86250d2226bc3408c750fa2177499d899f25561804619893f213a1d044de96731b2d258612e86210c36184c10380a30d2226bc3408c750fa217744cf85ff2556258449f813d137a26d435f933f05ae259a63ac6210c26276463a850f2c7626d435f86d10d523fba63acc75135d31ce12e861b0c2608241038c7301461a444664c7593b258ec36884f11f8d31ce12e861b0c26082410381cf04f21a442889115186700440118c328f8f0eb43e34c338b6e16f40c94be9875a2e225f3c3ad01592e26050964a970b16dc99d4b838fa20c025c0ce4d11d9) (q (ReplayFast.packedGroup 6 0x4b4c4cd83ef0e9a15743f29366899f333c4e9407d80fa274c9b584e5099e20144e28403080a45a48fa8197020a4e9203ec07d0806217c46c8d3c90bf133c2d6878f100a27148b4819710bd133e26789db170a26fa4a3c407080633da42fc5d510bd133e4a389bf12824e144e985df227213944968ff926fe133c1dc913f016e26dc0fb944b120d251e4df8805138a07444a389d30b6a33c44cd92d31259251e2db8b7a802716ac25280130a75133e35484cf128e25048428968900b176c40285bd0bf213942fd8d11136e32e448292f512d21ab44a387d313a5251e20084050b624c2c99c4805900a2e0c4ed48058bb63444689880503a20ed46718946900b1b442ec87910806101465e880510e20fac81c84e29a2725042d989b69a23176c2dc85f90a1e241465cd3b113362e0c4ed83ef1971217e203840310bd23668fa927911b1343e08683990819343631980270852152a685c0570b3d34263e9841e9a0f111c224860b001610c2682c4310d19340e33b914e992b1e442038405192925861f1908701be07a407889609a0310bc2168cff801648c267ec401080e4c7c38d90fc99f7145c89c4cf9919615d43b1914e99ef32f49304cf5808a01bc0554ce38806101427585d919c64bda679c7d1020533c63c88407080a175c95e92b4900b1e4420384050bb22012267c401080a133a677c0a30352232c3ba81cc99db1c4c29c4ceb901e5322674c31f2a6132e697b88731325134e20e8cb90e265164b6086a309a64372673c0c12be1335e27592c6992b4b242ec92bc90bf32f4441855e8a074ce435788e310d212a203ec503120a144464a8503120a14442ef9017137e4ab44be8407080a07442d7807d13a616ec9b5914b13b627143c885d7257a54aa03ec1d50a0624142ef92ad12fa217c4ed8cd5136e01f466b485f8a0624143e7c51121c5140e3e7885f26d6274c67389410bba335428189b699cf1f3c89c49ef90f214ea42fc85f0f9e274c4ed89ef192b44e44a049ef8bb21e3c0e885b5197a21c44c9c5d90806101436896168a0710042028503099d17f62ef85bd0bf9217e64a87cf89ca142c3e7885f080610144ed89b70f22176436884d910e21f9c47889ef0b6625044c983eb25ed27be4328401080a32f425281d1018241744a0485f8802100c20289d313b626dc2d886a90da21764251913509b11f3e28584e50f9e1004201840513a626dc2d886a90946218c83791f5020a136c2ea8b8313891f3e2ee8401080610142dd87cf136e56341fe810310be250436489690b661ab4251886320de40e426e494b93de4db44a54ce58da213e49634ce38da24b3a66ec503094913b6201840509da136a66dc92d137e4cdc4a04cd9880e100c3a6856296fb16e45be4cd796ce250266ac5b92111334e05181c699a30dac7994b678d52490a267c6a9099d20164028b66999f26dc482936d1281222e95d888a927b178c9754025804a24f2666c8b303f5207640e8aba999756f439e94a484db3dc46f5826d1e9d33266648f9708ae3eca664c46308ba3dfa197c72f18e6514c1974cc78956151485a4cc5903a16044534cc3992e33068338c9a815f16c40574cbd880a101c3ec4cbb87b641e265cc5bf29be404c0af88e52a9e476265bc5bf0e5e5b042a495590a4a1ac4161449f881e47ec05f449b893e126a659c16b081d32be2ef891903ed190e343821b2002190c96282b10e4e0b0a656c4b52c8d327e0d393a9038a04340888632992f16940574c8387ce510a404cc3310112fa67d4855b1d252e3681a87d48317009c0c5819101be5202551c04d2bf129561e0904093d3045417e441b8836238a4f1c8bb117a23a4802955493c30a245c64011802232ba4e8c011195927260088c9e8497004412542e580220b924cec011133926f600889e28127004404941ab802206aa383c0110e0d26c60088a54931f00444c74961802227a24aec0111361017e008805e92b700445514615802218524acc01113c118de0088636881f004420744d580221352003c011000d254e008895c92a300444ad494f802225624a6c0111a3925160088950927f00444a7493380222532495c0111289248e0088932923f0044491491d8022247a48cc0111239241e00889188f5f00443d749038022241a46fc01111bd237600888dc912b004444a48cf8022233a464c011119122ce00888b290570044415481b8022206a3f9c01113791e9e00887f28f3b00443ce468380221a0a32cc0110cb118ce00886328c530044314439980220e621c1c01107051d5600887548667004419942c380220b0a013c011004d1b8e3bb823080c7018c8b644a183ca079c1dc858b03ed082e13a8dc2840f09a46da401984ce09cc6d5401180320c4c00840198032128410582070dc6320a312c75f28e5128600882b912c109ae2868148841316f48a54019925600644a98be9192e24fc48189d128a2004200cc95304d60824103938d120624ac4e485df09420a7414d862519321de43b794310f4e006264cd68d1b620d8a250d38d094109966d982651e96098c6f4426584fa09946e0497b87be507a24dc49b1c011e369c4878d1f92118c6ed449f8f46126c24f48d7aaa23cac77e82631b9520fe46b952f1dee09c478e481d87e220fa310c5091039186e2d392d7263d007e27b8ed48033188430d86e512f6) (ReplayFast.packedGroup 6 0x4c2d481d1080e100c20291f5020a13b408194310d921d7427187e710920c044858d4a89db24042e887b3002616a40e88407080a140c4e984f50f1e49c4276490ba0f6113c03a91c891ff1d8c3ac82c28ed30fdc3b487ca91fb1f3418046998d3241b2445c6b90f6121f60d48b5083c307840c28021133a1e9c03a893c90ef178c32c81fa8ccf1cdca5145f1916607e2079c0e101e6009a2bfc41d0a1a5b0426144a991b215ca172c3fd05c912861d685f08803103407685c7197107c67fc83b9274502e605b81c72a1600fc013407d90fa1282010c5e30a46170c0fa81f9132e19641e280b88027004c4a0807d120200844e281f1125a174c9d183b91ff2169c2008405137e33b44c69359242603042548667136d12a64828501136d07c625484a103e22494267c3e325c907c6254840d094207c449844a183524e8c9d384a107820ee408881e92c0a103a254c5d30f22057c47f804f095223f42bf888b10ee0ed447487b9099e23dc36d89268953170c0b984a891ff057c47f88fd0b8605cc0c284a98bc6345c0fa84a9132d23fe2008d2b111523f649a887d82ee133e0b58d17274d008643e8021127103de68b81f4804301f4480894101ee26dc2d283e70ba6100420284ff004217a44df889b10ca273425140f79282417424b8941099e03dc18a896890fb01f448085d31282004c200840711fa282c97c905d266e057c0608a010b4614ec43e887910d2226c2f484f71142252c48948fd880a23fc0bb816b11fa06a4689897d09ee229a47fd2f913a523f60d493a3274e0f041dc83f91ff2242c0bb816b11fa345c47f490ba5f212840f4891b01ca16340ae8d1691fb1004203815f02ee05ac68b890f0b4627bc964488b880e10142d692390aff100420385ad0a7512a606c865880fb2504009807d0afe276c4e989cb138a1d7c2d3947323ea1b2408285d10951219e29581b302e2477a2bfc5030afd12c63c985230e5e12c486b457fab1a276a281c7cd13b500862d28401080a0084a3c84a480431004203886710f60082276c403080a174426d44a98806101427184f50c7d004e009894083db1d0c3e69430802724b403e8993095215fc009891703da4cdc28141ed80fa27d4203840303da41bc44085d509da157c0828109032e464c4c141ed8b921004202886310ee222c0f68cdc911701f4200840702be05ec29d8a02802724b44c984a90afe004c97c888b0b9e1004203815f02f6140c4f5853b10f2226c27b85e8802724b44c984a9111615fc28092f902be4174060801319b5222e2bf890b09d24be40af817b121e51e4009457f93a615fc44589010b9e258c48584e9080210142f488ab1136251c47e49638b9e15fc2008405136e14042f488ab113625a44a3c86507c64d8c252490180fa272a0f6c07d018203340f683e312e9222e4e9817902f601f4445817b02f2251c0af857f137e173c20084070a7621e444d8cfd0bd21404480494793d633b44c8488b92ca280a254c92d095214e67fc937f07760ee407280d90a7115fe03e85a70b6227d229cd4f11a2e241c0f944a9925a264c25492f9277605ac281857f1116217c68c8a0913461e4429c488ba5f2057c2008407080614ec43b887d110221a4af592f902d6417406093bb0802217c68c888b0e9a22844d0488b880222844fe457fa5f205ac0af93bb00fa10042038403140614ec42f8d1910ee284c4d488810bae1d342ae450380fa347450185ab13e912a603e84a90b4215fc2c1960f2036222c50744a980fa100420384030a06057c0bb816b0952283c5038d171a3214ec8fa89ab10ee2854440874d2bd512a6281816b02ee057c20084070f1e251c29d887710fa2204434896301d60304254496382f201f44b1896599da26524b1c16b02ee100c4b581970e53345c394494780fa280c68b8d1923ea268c50485398e9a251a281c07d080e100c29c8a03140e27ac2e7850303ca12841f1819712de157c83193388a7301f44e584010a7227e44b180c101ca036448389ed22d2261468f8a1492c7100c20281e703ca12842c583b9032e07e408284e9274914e62e784070806140c9ac81e507c614e4441855f032e128229cc401080e21e480285390e36264499c89648a07030407280d901d6241c4f69169136e1004281896312f2347e450884d2591140e20084050a0534762d185a513d512a6200840512d212a44db488b80fa280c4458994932724b42e3899301da103465cd44b02d607ac1dc8d1703e6265c0d28cb9120d345e0888d169a334ea467b8d17821a009a4c9c92d1326345c68ac17b1ff2512c68a4d17937e274c9098ced131934569bf83bb01c253c448380270772542c0f94d1387f222cc0f94ced8b5a33f2445c78f0802101c20285ad0e36222a4c9c07d1396241466d85a319da276c2e785090bd22264837899299db168c2e78401080e14242f4889b0f9a21e467693689a23241c8b44d0f99ee0fd42e181f303f206c42ca840f093e333a67bc1112741251e2e78407080657ac4a387e5076a4d9a678c7132069199e2f48667094912a635784a899c72dec8fa4ccf8732460a65ec7d502b532e62ca849e96f70444687495f87ce17244af8499009e151c21a864b18e527be4f788ec90bf45a4402d05d25f226748fa40138802101c202801280fb20142038403138a24b403e89db0bae))) (q (ReplayFast.packedGroup 6 0x24c9ba481fa0de268a324c5e32762207c1f18fff0c920fe415681f903ee045c496865901e255ac0f28815009a164416d83cd252e49fa500c3f1124927e6284861a8c9327e43248a2283c30f8c2e1881503c207a24fec0df017e163c40a49f98c9227d61878aba93df037c4a249d392ca2b4a324c81f1ffe19249d3810527460fac21f898f94a629ec4928a708c93207c185c98f0f464e9c21f85e706161dd4a9294c302d6009c05b905d0fa90c2e4c787590f46274c04493a7035207c41f185e3061654940e694c302d6009c05b905d102a16342ba92170f1648dc3a08649223d263e3d193a7035215e44ef88cb00ea163401380b710290c2e3d193a72762274c9ae81a90bc60c2c2e492f920ba4da4872898f02d6037c3b8877d0cfa276e03a802686174e9c9d889d326ba10fc1858be518622de411c8f488617274c04481f11ffe276c4f78bdb06162dba4f7c9ef12ca2f8a4f7c5010ba625944f5c61b17b9276e60289651799274e3d193a70352178c1d69525039a530c0b580a7004e02dc40a858d0aea4a942bb49cda64623d240fc5e7103e0fe49d19642903f2734b22843f0352276c0fe8b33161e174c1d681cd014e142447a89d311e6207c59549dbac8a06a421f89cd075a0734053965513a6294c53d8a730ba623d428290c921b1274e0d485e325d64a948ae49cdaca627340fe830d161d2736b2989cb861a294a105c20b1ded27163a1962d05f9270e30c92ef06c526fe10d903305ae1e94a5f49b7879a26aea0b927f18e6183c643499b848e0a7a4a0c0170016064224cc5c9093112f69c384bd18e5214e36892c68a6714cc5ac831a900b243c17c45338a66316a3d7c0f1004d14ce56b831b14ea14cc0fe8b2d0f5e2f7c41588528f5f217c4a08c5e8a6729d428487af100a0c6c53a8b2d275e16a464e85ed1766226c1f2880f0a66312c35e903521ae1cc462995e7181114ce4028b2d14ea14cc18d480594ea214c56b882b13351ea63e6810328621ea438547c58f9a49f4081870b28611ebe53a8805165a1ebc9cd8bb2894f1ab425347af900a1ebc4cd45338b521d1c44c889b101e219429947af86362cb42d48a750e8e226444d880f10ca14cc62585c5135514ce2e885a903a2032ca0d8c9b29b20aac450848b0766302435188332b7a14cc629449993560fec1f387932b161f343d79369267a1c8c396839511be22a4860941706565a2c24c47af87ce1f349b487a90f5e1c8c3e249ab8f9a49f44c78a0d0f8b237c3ae87c48e171d5c46f41598e16056429749a98d721acc16148058bca0ff418d880503ed268e2e8810913431b5457c431b98ba29d418d8853862a2eca18dc99b06362b5c53a89fb0bbe0fe40fb8117120e214c18b8b7290a70eb404e9625039e1a3c526804f008e3104429812d026236324cdc99b14e902be0fe94fd20ce02ba415c3f9055a0f8c3d180a51a2622cc483951f03f102960cf816b01490c6e53a8315176626844cd8c5b165a07f418d882a93432b5c53a899b1ffe1e8c28c8951197a1f5427b8ed5025a312c3a98c5e93370c3c5ef499587a607724c9c5b90be6142c6854991808a073a4c6c31d20ad25f61ed85b50d52532c9aa497987725352252c41309492506183896512f22eca48dc17f03912236689859302d647723edc1a700661d843654421884213123d1c3e32b051b363d187da8637316c53a831b12822eca18dcc5b14ea14242d38ad71ffe2cb418d83ab181217443a390491976226c62986a3101e4014a1194b3202603040af87131fa10c6e7ff8b2d18b629d428485a7111a1f5462f93af0bda226c4079005284652cc80980c302be1c4c18d8c09263e314ca29800518810c6e2d385ed11364014809889911d232ec35286a7114a0f6c0e882b913860b7c3c7881b07ba30ac97383ef0ffa0c6c3db884b0d9a1c0c102488d9ffe2cb462d8a750a12169c2e887471976226c351880f200a517ca1194b3202603040af8713111a302498f8fd118a5223615683f907ba5244a7988df123520ae53a8c4b18b6357c596850115ae14642e8897d118620ac1ea8c08840b08144464285850a56ca4c2c21b05421de41b1497d8d8a25f476649838dca51ca4bec6a90d562eea4b0c5bd12c1223e9648b408fbf0f7416c401380261f7a446c01311191f6e009888e8c13004c30447a380261f6a24dc49b0f450ec657c8ce510e20ec480e47538d5216c4a35886310d223a4471875325ed25e67ff8c4a92eb1b643da866309b125be45995b092d353a481081ba92cb209c43992c892c70304738494ba98e570475e832a928f0f5446149418ba2188249cc4f7198924d61fc89fb03ee067c45949318b7a4a4c0f4804707ea32bc05b913c925b4be44ce905c924f4a8c15549258db613a4966405f87ca017a48dc79d28e5245e0828af89227107c87f903486fb0df4487c1571215038697c816b20ba4eec68980e1120d242e03b81ba8ce319c48b99428920b1aac1ec84f520f124061568a049093103c73e450388424eb2276c5bf09aa10a48ec44e38cee242a201c105274d004e009840313b5101e2e888c2880b1cdcacf40139202004c2d484e3080e10149db96ce89c7004c48081fd120a004c48085a903a2100c4ed84e3192a25f2271c407080a240400993b71106174c49689ed11ee006c0cb89c519b2266a201c9010ba2) (q (ReplayFast.packedGroup 6 0x1642f3857b0ebe1e5402c83dd0166179c28c8444914319240c5488b906e0eac50146b987ba409a28ac2ad07ba145214cc31f0ece0fcc1cf829924921a761b08349ab8a439a124c5e709ea092205dc3dd23ea0ff48b49473017653541e383dd05a60b641a18349240a1e1a303c4f51a75147628e87d48b9719242f3851909ea3b522bdc5e30d7215ec3ea44458bc647d48b4947311fa01c49f1869d0b96192c2cf8567088a181c23e48579dae3adc02e8ec090630eac3eb88ff0e6a3a643c547f3919614a40d48579075632843ea87850f121cd43368a0c8fbf10b43278956840b34f410247198e7e337236cc5230ae601e48ae451da906228cade8d4f0b822d344d4851d03121d8c22190b90a3215e41d4921b09091b5e2f187370a46567c8ce85bf2d7a225c02b854119da3522254c3f90bc6148c3ca91f529d222cc254842524591ae6a4185232b7a353c4d48443106115ee2f1852307ba1e545a8875f23ea0ff4a3985730ce602eca6a9173078e1f7a28aca13044a30ea198c9a929b5081628e878683bb171449940598166192428a80592d5629745178b6914e63ff444d880f2d4a057cad78a7114ba057c53985d107a62d344618a788397174424584e909b5016628a81cb0a461ae4059864909ee174402c85a90e8e226444d88e920de203c64d96a502be56bc56988cb0e864efc4e38c2726862e3202cc51503961ae405986490ba2179c2bd8b3100b2324c1ea889b200a1e7c389959f11862ca20e5c64901661ae42e884f70572179c3f981d10b520f4c3a38899113641bc40790052d4a579c66d81dd02be26ec56a80c10186271c0e58d4318ae33143cf87130e2e1c64198820518521d9c1d2814a840b1e441f787fd108e1b5c36c82048fe7192405986b91656168c3a38899113623a4802931f16624ec447e86cf96364d1c59946b98c9202cc58c84f70b5217442f6889920de23a435c8c0f27624d1c5fe46638cc6215a35cc9c715810ece2d481d10ba2506c065848b29b20ecc36788a08d331a643f9467bab3e19ecad7457b91fa0f9429192b90d7206a444540598b42178c59e8b390a46567c6768ce500b224720e5c1a9169a1af42e2841f206a1c1c3b6877b119615e40e5857b2a05271e8fa810503521d7ca3985790d9210dc2704515816619242f38ce92d5629bc52e8a2f09de17442f6889b101e579c53996a502be40141e98d4f14f226643cf89c70e2616fc2a78515214a3c2a6a7c5230b820f943978b4d21ae40d494e4d4d8b4e16a45984d4b8b52168c5954d49892619646a2d62719cb1d8c6724d4398b2303caf38b329a83496416b4d3b8a363b2267cc1a90bc633e2674c6490bce146c27b8ec899630ab46584cdb99365a940b38c48971b31446078c9b166528a62128482944301148b249418c661532254c75f0951222e3ea90ff0b8227020c5c5e70315201e51795e714b91ec61f287750ef634f42bb87b10a5226a21a9c807111611541a9488b9d86118c6d048079d663ae422e8d9e8faf1d7c3b68b8c8e0f0f94396888a8d271d7c383451d87ca1a143bc89a90f6111ce66d80e3004d0b3e5108a2882e71e541568806816725041678173016510d6305843488d713a45424445a7c6192c23f40b381660b3c2f0875f0c92111428e434b8ba22be21a2c60b0d2502ce167875f28e606dc66c81b307fa217c2f0879507c6179c0598ce91a761f5c2398673216a11ac2b5834b068a1e1a239cfff08e533a6324851c8167336405946938c1e183419590ee8a3b179c7ff818b8a3a1a4c764417396a21d7c2f085230ae601e42e19585287e0f8c551817303152a8e1f181e8803f146400f4941887e0b3a222c577088a2502383cce90af111ce3af89df28e60ff43ca8d410d1e1a2c23987070c3a520c35f8aa305ad35062438041060606441a783cd06961e1a69dccd91a7615ca383c4870d16347438382b105b133a6a39927923911a7634e80bd09292d4e150869f090527be42e908f16a5263e1cf8ce8859f27bc7ff82cf274620ac9d383eb020a263a4f7c2cf144511162bc8d3d088a27bc40a47bf8bce1efa69ec58d24651a8635082c29a77163440a46bb8d761ad41614cdb99b6009a69cd5f92bba120a69bc2ad05a50a16142826c9a6b04245f2498587522612325c4350d3e191432593ee9a671d1c44c8d2f91d2410a695cd231a4934a63b6877506c1349e01695529a4b174ca1987469a470fc4b504d21860602fa66cc0df19b1347e10e80529a3b1a1434582c2999b0fe46664cfd8a5215da35cd6270d72435a664c2bf0b3d1fbe66487ee99db4ef45554ce58a46247447f8cdd884e5af266dc303238d1ae635c86b311fd336607886589973163c05f4c87855a321a64ec3ef159132561d1829a990f0f8ca994299835e0a62504c1ad14111ebe06f87ae941f168c5074b41864a04ba4a0c3e30b1a14ac40a81e901e20642388c06f0e21135e28e84d68617313c624931f18090b3e1858fff0c92179c2848b4103c2178c2e492f920ba4eec06f8a130cb207dc0fa86e70236250403a807329061cc495f96930d721acc16782c32d1a1d8c3bf867c96831f54a434a15878655b41814a138bc60fe40fc81f7036622ca185c82b0615283e2d28c68941b0b0c3738aaa941713d430d44fb89f64362504c1a3004d281e2748a86940b0c0c1e64a03804e) (ReplayFast.packedGroup 6 0xf1c1de83609a4f207c44c4ce9992e226444d88e920de33a267aca47278628ba643cc87139223fa676cc971136226483788e90a0233a2536c3952129291644c889b11d2401495a8a45267229b2675c5191d911bae37386ea99d316941da4ce5aace22624e2c243138a471266ec4ff19b717a444c889b11d241bc1dac79109161b4482192f709b2155c1da87d8999707d4a09813e998b13a4661c74d020d32e608a959713d92c3695a92c91619289e5588a2727322a5a657d07f07060f94826840a991b033470140b3991a02cc18a8a22991b02cc00f8aae98f7288ca368ada98774d1c5d14b8d8a323f32059c5e30ff602ca591c52927c12c4e06686ad28d523ae47595c89603043c089802695732c0499c8b2295570ad43704a518906144a524c84d055528361ed95a0940f04145004a05a672249e35780cf124d280e2e980370f6927f636d8ece93870fc43c894e28e7f512436a889920de0d2a175d1bb0ae50ba64e182eb05d23902115c73f031208aa4e3c6a90d5a2ae2114c38313520b6416b82b1060608a4161463d8c7a15ca314c6292969270e79d82e71c951f8627b87e0850b0f9414240bb860602ea2bfc5bf0afd21260078848901307f466146e383822022321c3e11995141e1d4864288cf141c23342558c9a1b8a0b4c16904a9101e37e840686ab0d5469344bd809212f24d8c5d11209263e1fa8cae92af07f46af493384de3232492c01f0a6524762368cf491ff0ab494a48eb87e6292230ac3f30c290e36327838c899b176426647ad8f9a1eb2469c697136123161fc8a50917316dc45c48c384f642ca453c4f7140d228627b8a26911713a42778c3c816713d4059483189d22b4a410c5a90b4a2c4a3f9cc2f26722e8a3ebc5a50b462b7a382c65903ed170e020813e81671c143f987d703c202ca010c5c30bc60084072899681672b4c56d80b31582174431291f507aa1b24082935521262be20f0c5e310ce078407280d91a2e207632c81f483c3178c43381830e52196468b87de81674ec42f18ad315762b2456d8add07da122c2e886db0f72229c49288ed1446041480281f903ea4ce41dc81b3036e2abc20781e10166079456a891f263e2b02382c7f3103a18948fa86c9020a2b4c56d8a950e0a0f6c80e8870903b1fcc5698abb15b62b7454a92c90ffb0f6cac747f391fa2b4c55d8add0b4a174447c418387be060c0f247d78fae007c89647f1861e0c545c847eb8b4a5a423f0c4e914e11f7e0fc83c31972265a3eed68f17c91f5e00f93de8f63032c5d746df853a0a8c02180aa8aef1dd42bb437b8dbe10221bcc3db118505a60b4837b06f215e233ed5431e1508662d282188887110c342867c8f573abc93b82008ea31414475470d8e1a281233ec7630cf91c7e852944505a909d614182751e391c3e6f3812b1c611c162e892e08dbf4abc87c46d78c8257ca345c58b22c5196ea8196bc8c970114020854a8c9301ac03792ea8c7b44842ba45cb8436270a2bdc4b705ad10560178414850b1d641424537839e151c24142858ec61dc429b426d84da0a146e582711e5514de4d487aa8a3b49442b945158b16165426444d78c164822254c04728b9111672f8edd0a6e3ada203c6f10df63f1a1a7d29f05ad0cf63998c7a860341d489185788533169c2d28ae480cf1c1403342679b7a099c6e34227890634e4a4682d48317166c38783cc8177009c3d780be81670abc4fe405987aa0f4c5984039867a1fac452401f8072016405d88a30166192400f8a2f14f2062c33d8248831728bc1ed840714e1007e05d818b003d08168108a66817700e405d938100b202cc32482052d5629ec27a86d10ffa263c5334205803e02ec28a8058817702cc32480bb145e294c1028a7b0ba60cc447a420580720c0205dc5e70c9202cc02c803901760c0420f8b3d0dce2aac10288310fe5086627f88ea817700e42e5401f8c9200e42f3801e807300e405d80590bce062c254851c807300e40598a2f2d5602ec156805907ba19242f39483043232843ea8a79218e1b7c46f8ffd0d76089c44d8ceb05b5086601c80bb00b20f7405986490bce29c410c834f14f61f542e9873128920a6444c934914cd0d3e02c9483218e1d7c46f94e70756288a10cc03914e229cc02c86490bce29bc3ef84d6807300e405d80590bce1f543cd879319421cc410c8837075653942f181a9199908662f38519016655ec28480590c923b44284832d0572178c1fc953503f255b45098117194a00a4785863d04322084462871f0e0634cc56e403981760fec3ca87b3055a016432482b90aaa520c863875f11be089c39a8ce90d16539c76f94c50bce142428c8f0b1da23b2c1a787030cb639743a880390fc2234a198c7f111e5081640e8adc83171b5c02c40bb8bce01640c58ca10faa17843ca87d70175062e059864903165aac5178a5314e213fc4758a7b0f9a29e41ed84068317016405986490bce11143ea857b03161cc41d594e511160abca4193a7035208143b183308af7179c02c84450a3a02ccabd8649276215ec3a18d2b15b915ee02c85e7088a1f5439886490a12147445085191da2178ca418edf0e0615ec2bc820508861ec22bdc0590e62192428485e70a323b4422880b32af60f74196857b27c6439c3258e5d0fba3ad22bdce3b103a34d21a4c73106920ffa222c43f1142)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eb61fe87ac8b87451c02385c2959f2b3c577874d15d138be4f68115014257546ce819f09aa144c34785370f0d1fa63ca83fd020650c48fa8e2f22d10b162da878f07a2033c162933911b6239442387e9269d343605081a7038a05ac0bb8d188d5f16fc68641ab8356383426a42c58d5e033c16293389beb45246fa4b7ba2e6182c82c457f8342586a262c41d21ba124426295a70afd00865bd80209c6b0eec0ae4e2f856e483270ed5231bad385e02784309c2b377c7ea82711e81384e8c891810e811eee04d808f004d12f6619914681b712f406d8ca101de1af481a841f0ef61cb456c87bb05ae366e9318233012e073a3ddc4bd206a1af420f877b0142587c01182af1b350dce18e87bb22320dca41bd3a7106e345a491c9070b1a162c0fb81f50782044468b892302b9384608793b49c1b0c940b792fa903b178c40e4e0987ea33dc0f98e09028936de4e188ec897b2ed456c80db0b8a12f456c80db181638346db4e0f814240520d7c3a5035d37464e188ed268d36d62148918897b5a4c6da81151ba212f2706c1150dde23dc3fd89ed0036318c62d85cd032e06940cf8c2d0e9a135418e83ef0da21eec6ce88ef04a24152704c1b109a9380657682c29bff1434a2c44b18bc612c26fed43102061d5c9fa89532a9137de08a8243252a47144f482b520a523ae1cf88ea9beb45049a884c89be3028c28681409bdf113c3c349f389e227ca6eac50d083a4eb23b4d1910ed13746aea84bb1b3923ae398831f0d0623aa0eec6b703b926ce27e89b29b97162c0fd4873a92621cc32b4cf999f24e9a6e3c3c71b5f0c8c3b24d99891634a2657c633038d1ca608680a102da07121ecc0a10742327a06dcc4d09ce36bc06d8c6107b24d5446d88e90bb256845f080d10036316c95a8c2c87b30f541ed83d918162cbca1c8bb481774a841f187a301d6163c0f2816b01d6345c39481a50175210e0bb81e681b736bc3d984e701b6210c657884d96ea0c345f04843976a12f61898b7481b736bc3d984e7097a32bc2738daf097a4ba459785b303a202843c88be107e21b4c24585d91b8e30b41d680db020a044408689a1125621c43f38c550fb223c46e4851f0f76210c62d4845908a182225ecbb50d5a372c5f084bd165e36642d980d10036316c61686d10a7e2134a49481382be204c0ef4dcb86122ed26e4c7910a424af4a4947a58f4a55fa6e3c3ad0142069c0e64dc3820a335a06dc13f01ce036c6cdc907039906be0d781cc897b417497c936f097a366c6594dbd835207326d7cc631b5e2dd418686ef17c136be2738dbd1b5e318a6e0c9a1212658a26decc630dde36de5da8db586122f826d6c3ab014236b26d9c2ad13da006c1fc8115033e069465c83831b39367e121957911fe0e846cf4daf8dde2af61d68abc87ef0fdc7464abda3ea45a4a6988d5022204340cf8abc9b5b141c9784dab8116009a6d3c4eb260d368e3b991f2995f27b41fc8115033e06946574d9f8226043c55ecabd004d285e50b83ab01464042338c7cd07ca19c26cec0a1027d366e0458f1885170eac145416d82da05f40134d99976a033c5974d638baa49ca549c15f258528361ed83d91525279621c8fb48eb755a499c44e795a62b6427385df0eb6288c4f28adb12fa358c54a475b95b2139c2ef92ad25ea2aec54a875b15ba17644f28a0d15b527962dd89e49b2f0f6c2eb95a08eb74bd454a85b303a24ab455d85df23ea0ff43e88b83020a017c9558ad715b62b542ea848b0f1e1d6a4d6c5df22d20ff44c08b831359335e24586d119ad34a62ea937c89cf2b646cb84e70f3634a45694d9795b24ab449d44e796b22b6a252c5ab0916139c2524d958e5e205c4ee854c9b270c2455746578baa122c27386568e0b178c382465d83a24ac4290865c9b2314fc43488e32485363e2c587fa95db0fcc12183a30d062bb26c4c5b70a9926961ed89a49b0f57140aa4d85877a0acca4a4d799af2111a6c1c40f03d504be402812e927724ec5574d7f9b92573a6bcc9731af12d0615683f3168135f621c92ce9af72a5456a8167158135e6339908f05f935de243866d08fd35ce55d830f144535be1868aa4943b287406680cb1525287650c80cf1439204e40988690a7d1d6e3ad89a09adb0f8c0b94c7b98f62b4a6b1c96113e934a663d8aae92770c2455d491f87be1e541fe85e5066645a4ab691f5291630cc4a4893b123e0adc0818d2928e5060e8b48cf723ea06c420781831a2d1b362848a56887710ec21e86cc8ad71d84a39814d0cea0c7c1fb87950ad51a6eade873d0d360d7c3bb900a9abb021c95a4d5b810e1cea6acd2c917b5343e15980268ce31f141fe8103286245a433893f506fe531a3efc439184913461ef95c509a225542078d1703d6162c3ef47a799ee343c08687a7199e0e641dd80e5081e246497d4d578e6e1e2a3f8c7f127bd0cce1f183329aa70ff440291c892170ff43ca82ad29d2045481091c912160be26a8c5e507fa533c8fa4d4f8a321f3476a4d498bd2226483789a0866703ac8b491f518660ccc0f247ad87ba1e543e68731285249f435987ac9a7704144d04d39861a28e269ac18902ea246468b91c89997345c6654303822a1fec67b89ed0b1616540d8849f128905c607583e32ad620540f28cf70b2205c418192149a6722cc47f485587ba0ab442a95349a57) (ReplayFast.packedGroup 6 0x110c16146078bce181a3d2c5e70f49396e196808907f2179c0fc85e325b628343d2d4b90c0d04e6196808907f2179c3ea83e10b8a3284b4987a50d621adc1e38323058604e4337866905f504e62f3832d01121f5439883f90b8a5a4c65083e10f4a1adc6e38119064222cc72783c70d620c8c161909b0271393e95795368273179c3ea87312b2a393c28d81391b1629ba727c5e70faa1714a5c96929bef0e7c18f8d6f0faa0f842e296931bee1e92725c3a92a3a515402090e69c935714ae34dafacea2b426c9ce4915b9343e1109536846308c43d294bf1b5d22a6ac98aa1078e57121cdd099115106d60da839a955303fc5138a1d1c052a86687959295233a2c2ad8fa091af55942a8426d84da1ffc46b461995222aa49e18aa087370e6cb0341b584864a540da839b03620acc30c8026941b41dc6c982fc8d3b1a745068ada8d3b0a6427a85ed1136401456d935513622ac234dc3e10d361a72450c4ff1141354e1e3831f1aa5290652086f10dea3f52520cfdf0df63f5a30cc2212b86186251bca37256a2902723c147097604fa57ecafd13622bc2402c3c71009390e46f94729c830bdca8994969bfb124c43b4df38232045c1fc82a505460bc411089429b57286c18a8aa09b270be4826904b0ce60f2a6b7c11507f20ab41ee891101de524420547bb8f7611fa6aec079134d34e615991c69a53404c5994ce58a4656ea433c3f910ce4e4c45995b110ed00de2e78509006e54aa3b5c60f0c161daa58ad65906c52416557890515b51d3e04b8daa8d9b26740e6463da0ea18f2304d6690f0d09ae051826a8a0b169c2828abd0bd233945c7416389fe1b32009c52102c61c5421d80132bd61d3c3044abd8b4e090428292d6911305b40e747298b52168c58a456b89ee294a044c089157a15ac5e688370e5222245878bcf17be16a4721895797ca22ae2e78d5c8f5b00dc95a456b81122af45e6856b14a62f6c2d285010f5a2f941d588ab003e189c0788533179e348c587874d03fa5a42455c7ad17ca174c529856b17b614045c888ab27322c3a455c7ad17ca174c529856b17b614049b788ab17c51eb62b58bdb14a6537458787f10f5a255c5f144cda56a1d3447787e5099915ae9098a53161e07f42b58be50ba64e6c5c88627124a2f3c198c331256915ae1d58a5324262c3c0fe85a927ca2f8c69489250b9e15aa694ca5327362e4255ec0891575285e92c94be929717946fe40899296285c0448d2906122e6c55e830d16b934a6044894b142e303c1848b9b0176392c58c4a1781122b02503ca07274d252e044830f14b91c362f283fd0f2a07963d183e3014a403cab69591142a1c340f283cd28e6464493f42b18f2a51ec158894a90af215c74d48cda7c6442216cc4391f4105c646692191b7d022604481711c860b624d3c4e323f251ca16cc7f1011205c418782d903021cdc1018d3885b310fc29983ab01e20b622b5c4f7259637ca16cc7ad2612173c1ee85e507fa0c3c5178a7909ea17a444d900524861a8ca6a8d5105b1157644d897082e302246c98d6f0ad623540b84507934e13621b7c2232cad07166df88cd290a4aba0b8c21b07520a7401d92050a0d02260b880891112157459985a903a220dc62f872918624ebc37386d509ea071450b8c5118b21a242458d691a51071627a86d50bce071472387d4838b317c9d783ab038a3f3c7ba8c590a1a148462385e908722264440896b06de57aa2aec8370aba285c9d784f51c8115762f3855d0faa20dc9d78e4f0b52356a720d67111f127de1848bb093a70c245d9455d8e5213d441b81c5111215742d493af11f1157658d8b2d1c822caa252c413094a075c29d44cd8b5207442908107099a1572044c17101120c3c53d40899c960222435c8f511e621d42e9932e904f13bc2f4466790ea21ac80185e8811302245998a2f13a6007c3138b2d16364ad447887e70cce209c59446678c4e2c6c95a88f10fce1d3436d84f70212041c4fb8b2b0cce2c9a4e9c307160502261d580f101125a3c53d408981124ebc90983ab26de03c4044831b02f24f2c2c5900f13a60f7c7fc92132ce239363f085e893a7226444d88e9200a4ad43f9c7f3184d05c672689d3152a2b746c9945b12f659c456981e115ae05c456486d309fe1d345014e4f92f632841848b0293a7393454a8add1446274c5118fff2255391e1848e469c9b2b74725d2c911e621d42e885a9265d392695a8ac89c8f32845dc4dfd8f9a17146fe44ed82220434a78863309da345a722cfff1b25390e1fe85e523ea45a4ab6810d120e05b404b9660838b248c1ee81c4956b4f0c55a472987ea0c7c9d4839d034e52b467b8728923f1434af841838306247a210c50d0222345c26a8420966f06c48f54b35966e2c7c59a8e418e9a13d4083488f961a223a71fc2af238d38ee68b81432a8e07ea71cc73715df149c0ba919c930714ac68b487f911e21fc59b49238756188c6e2901101424872444d01b26b2039406c8922906f20dc0be88370352025c0e346178e9a4ad4444825a863345a40cf91f5087e17943ca85c71a2a0c6405e859f0a5e185c30e87571305221627f874d2d21189e1ee83ab07ea0c7c31394f7298e1a0a0e2c3ab0e6e221496f878b0f0a0c8caef40f182f24d649e580f101be162c48381f52bae0712535ca8b256a29aa574d159039d)) (q (ReplayFast.packedGroup 6 0x2a6054890d078e0ef409c418787f21cdc08a81230f260f8445195bd0c261ce471c8dc704620f341598027011a52843ce9094824716fc2148189045607140c385510a4a1d9207ccce50645023e09180f90166228418d85cf011e516c00340f9800e516c07c4221a3fe1e0a09cc97702721daca5740f98246001c39b832d01120fe42f38221073e0ea457788971a2622cc1ff948b03f20dec07c85930b2a0ad438c86c11ce1088609180070e6e0cb404483f90bce0cbc110831f166e4c9c68988b312b6009c3ea82b3080a0be41c087848443179c003832f0b7e048c39b832d011208841de840b080a1f54577895a88170dec459852702ea2c52110c32d0112001c2f3832f07fe048c11084050faa38e44ad440584921a3c6ab42218e6e0fe441a8d131166256c40282210faa25dc09c94ae87ff1cdc1fc85e3080a2bbc02b88b31bfa42aa197c737112d061e21481892b2a56e2091c3e1000e184cade8737065a02240919471030e0cbc1ca968b212a0ffc1d48367119e0ad446243ff9252190a197c187065d048e2f38123114214642e88aa88247001c2e095bd11460f843c98737065a02241fc87390d6223ac20584151c720f3415983ff2b7e1dfc44b88b31a26009c9ab80f9243601dc87c812314350ffe1fc83e10f260f3415986130e6e0ea41b383ff1a26009ca0984b1a9421e74370441587c21ce42e095bd07f20c846e38119116606ec214818911ad102e2e084b0860702cc56b41838e6a1ffa047c2990bda226c4328a27143a271c1554007865a02243d58007011e0fe415683dd29220454488840b01ce206c059890b05f219d43708799298e53a44878d12811f0cb404487ab022a0fe404782f9121a001c0598183075206d41228223060610540f9880509a110562e8869c86070cb404480b3022a243411185d107f20be433a87350e4e0b0c3cc869d07be07cc40283cc84470fe417c86750f260f841e6890f1aa607ec370858b072e5a4a0c1c32d01121eac0478223000e17440c1869c848f2ac4572884f152d088e1fc83031971060e08a879307c248541bd408f865a022415a83bd078e1eac08a800701660fe42f3808f0752091c0e294bf06c2088c36184150f12060c87391c88f130cb404483a9022a06d427a80b30ba20fe42f3869d0faa07cc2688ed5282618a6122960b0a2510561e3969318e6162c34d81fa848f0ea408a81b50e6a1cc439383cb048e1a1c31489e90faa47fc3c4408f865a02243d586ef0f5621dc003884109ea02cc2e8832d01120acc08a83f90bce283444a86c50d3a1f543fd8ed51dca38f4763858b0a2601844a293cb08a2023c1a88da9082a3a7a44ac3f9022a28341cf82b5112a07cc639895f25f2504c361864109064e0a44ac39f022a0fe444a860b209627a412c92670016572c0fd963f0b164d5cb494895856a1b0c6c7969290ef001c42083bd078e0cb4044811501660fe410b897710ee22540c18e49239122561968089016617442f3869d0faa0c0c3b5878290ef0ef41e3957f18e657247248dca90831cc442046298c521d74a1848418ba224123ffc62911be040a3d5c00711421e962f38cea8f3b091c34382a28dbb0ab41bd428385062a9a345d09b23510e6e22d8fa486af1c9c1ab839a8a5b23dc3fd89ed0a5a3b8c14783488a5b0a0c13b8da91d3e1b8c946921d0a1a1a2a003c0071dc10dee1fc959703e50d2608a83f913d20be43348aaa84eb09d4ab84323822a0fe486f81b7036621dc144c4d51a7108863b58977078e0c8ca9082fe842f0f1c1de8138838b0f1c1de95c4827359a44bb40a9a3fe1e12003c32d0112179c003881b063e0e7c993889501521f542f291f5029a0bdc1fb40a9873e0c7c1f095bf069244da003c32d011204e43ca85e50dde47d48b488931082001c1d4877f1c820dec6d54007865a022409c862923ea1bbc2f380a904ba001c3b9868f00763b7c46c851b09ea0bdc7558ea3042e3afa003c139065a022431480a9065a022431491f5022e179444988c922d20fe472581c51a1e256c003894906c60d8414483bd05f61ef429688de838b0cb404485e5119245a472586ef23ea0a94151822105ee284ca398d5d0f3a1e94a2f40a9865a02243ca86ef22d21794449884123ea0fe47208dab038a00eca5586dd0f56393c05447ab84021eac3ff8d1d290630ca420c3f9003e25a2314c7350e4e1db47214139865a02241fc85e702720ea43ea83e10b8a5a4c35b8629022a27b44bd8dc7069118a609c85e7065a02243ea85c52d261adc358873107c20ea442087730d0e1b8416194a1064618a444a8d8707fd21062f3832d01121f542e296930e620f843c983a907f221046878a1310ae07cc08b8119128602ac17884511cfe3ab476e8ed712663a9242bd54728260c841ff48418d6e0f843c983a907f237cc15181f31b8e01dc44a834882730cb404485e7027227b43fd897b1ade23dc619858b21ce1bd43bd877f0faa0f84b49935706ca0c8448782ef2b0e2104a5c931110ad1bd63ea87312d264d5c1b14139865a02241fc85e702721dec3bf87d5206a1714b498e5b03e6046473087a528223b5c37a8eda9cb71714b4986b70d620f8481a832d0112396c08c8e5d1cc34abc6d58ed704ee3a6a72ec32d0112396c08c83f90f4a181c834941105f60f1c72e8c3321624d5c1b24e5da906) (q (ReplayFast.packedGroup 6 0x25ec37785930a1a12d49488ad1240e07ee61990e703f50dbe1d488571c8d07ee37a877f0dc659d2087c32d03f6022412789ed022a06940cf810f06cf135409f424784823172122c7df12d508ae61d8bb8821f179c0fd832d0112043c1d589ed034a1fec2cb801b022a1bbc12783f927461f540e7816d0566088c3c291ff2769043e49183ab13da06943fd858b0036045437787312d260e5484a810f2baa572412c8a54821f1cc41f083ab13da067c0d2801b022a0fe428988a9075602840e681cf2c161a3c12282a502da0d6c0878def048d07ee0fd921326b2406c2c583ab065a02241fc81f922b208c20fdc3ab065a0224115818323ea25440be8363008608c20cac737032a54640fd436183fa2caa1acc17d013e073a115c1dd065a02241fc93a304560d4429984f506ab173c3d69406851f41a4147848286a329ec0fe8b3286930fbc3688c8a865f13dc6614323960e07f452541dd865a0774044431383a222d217fc24116610bce1f78cd685df090463242dd8a1a140a168d39b16350ad65a5939b15ed0a268c482590cde1212141c4e50f1a121c2848a3a84ab1c4c832407180e256920eec0070bce0fe40ee93a30dde006c4f681a5049e0eac12a879d20f6073c0b68e1123fe38ba12ac00703ba093c1d589ed034a067c00d83f9022a073c0be8aa0849f27b40d2819f003604541fc809701422a820eec3f9000e07741d587db030647d408b811902da0d8c695824f251e1e1c3c5875d0f7a284417d424f800e0eac0ee823123e9060e3938182848f120c242869f096e34e2118c11702322222115c31f034e0e74abe93a9022e05b40e441dd9dc20774a05422386b20b72110c1f9056644920e9c5ed1136203c44c88e9146e074c5aa92b51691085e61c92b518e107760ee84f50f4907ee1fc9501285a17c20eec0070e6207741f08ca90756181c053868f039a37bca5c41dd87c21cc46548143000e0eac1fc95bf0642371c08b8119116605b41b18043039d076e62892b5184d076667a8a7083a74eac57b41c595722c7a0c4c73118e60f841f9831f073e0d7c880864d0c2a0e7c18f873107c238044bb418781662b8455a8a9a82eb16a49ce81d8817f0acc087849301ba02fa0a6c50d21b9052e8c4953d0cf215e20a1c60b0c1a077207cc313148d02362e386c71289001e1968089000e023407c810082731aa429f410181660fe415685e702020454485891105f219d4a3b881b07f20f7415694912a421cdc111814a820302cc40d83dd055a1cdc1fc8101022e046409c834d05a6050ca1f893e8287444c0c48c33009607dc2c986388273046408b8139287e255209cc3dd055a5a149e781388203206c08083a90db90406059881b0e6e040207cc32d011202346b78007003e0fe439b881b01f20ab409c83a906f62bbc459413987ba0ab41fc8101022e0464459894323d600b4a964101855a0fe40f9837b100a074a07cc5bf08520624838855118665592047c5a90b4a2a5a046c08d065a0224047800728b60c0c2e7811507f203e48e484f502020e7c1d49597077a184c14c85ed1136203c30c812386262aba080c0070e6e04e41b3808d011e516c059832d0112045407c91c9036a522c08083f91aa6048c14c85e50606173c2f384f50bda226c4329005048e271c98384110a9e05d4a098e3b0c5206ea09cc08d065a02241fc80070e6e023ca2d811501f247240598d5302460a642f283030b9e179c27a8d5d0bda226c4329005048e271c1559307018210442a7922d2d8205d409c814d07ee34d417980be827304541fc95971c76551c10b8a5082471e4c1f0869b079903e6046832d0112023c003945b0606173c08a873707f21a74ade85c1072e0e5436190950c9a24344f494bf0752499cada93c0815316fc0e28429031215442c987fa811b023c19680890dde02341d4839f065a0224003808f01f204541fc8a0d024602a41a4866f051e1a440fd85930e3102a61968089000e023c046839f07f203e408a8a0d02460ea405486e313d902a61968089000e023c046839f07f203e408a8a0d0246179c05487d50e6e04e41d4814309ca061c13a84ef154d061e2df834306a2095490e84190aa1050e1968089000e023c046839f07f203e408a8a0d0246179c05487d50752050c0c38fa31bb63f2422e8282830f12dc3f7852d154d050e1968089011e045409f41398b7e10a40c48c332b6a1542091c41d0a1a11f423f849d069102a604683a9073e0cb40448007011e03e408a873707f20f8445195bd0c261ce43588e390eea1dfc5068dc7112e2a8439582550586093c4f682ef297202a425f84bb2d3a2a9c27a867c815352e40a184b51b5d02361968089000e023c07c897b022a1cdc1fc85e70246061c0e2808d2392354ca4580a90272040ca1890cd18ea237a09cc3f90e6e045409181391c72009a09ccef329420dbc46f87bd2bed02a619680892b2e0ef4a5f8217106a22a41b0957f243a551c03b815f1b7e0b4457e85d11cde076c407889b0bda1394b609558811b0fe439b8115024607140c380f90faa02a404683c70642201417c81fb048a165401384d5017d02361fc8737022a048c0e280f9011a05d4a29836306c20ef417c82ff21860882046c115011a3bcc09c408d87f244041b0835f06aa0acc013808d0961071608a831f166e4c9c09cc289004d) (ReplayFast.packedGroup 6 0x4fc27280c10bda419c4ca41ed97fe307460b8c1107de22120a0c4e92d2102a662c83491851026e2d1809b049a02a40a0809a8287025c68b41418b46065204dc09b015302a44f6819f034a045412785a306ce0932054c9ed033e0694068801b022a093c2d180390286174426a814109ca02a42f6403983da00e41bd81ed045600e61919169032e47d4082843f03da00e4abd832f03fa29d41aac5cf064229c2197c32f06470d540f6832306de0dee0fe8a7286df0c54518435583da0d5401c957b03fa02341a88a4714ba29c42e992b1101e226c726435583da0d541abd66f145d0d560f680d10a6617440f680392af62ca429080ff06a228bc58187e10f22033424581070bd20d543a6874511324ea40d3906f1066041449081cb0cc6323a0f6c1ed0dde0d5c1b242c585520fb4162436597620c245ee435783da1bbc21f80392af60d5c1b28bb306122f7a1b2c6ef22d247d40cb81050b9e0c84a6991690112059c290821303a2065c6138baf17b6313c18e83ed0f9a50c43a1825b110635c49a2435783da0cbe21f80392af62cb4193c5d122d2065c8fa810516520c86274848b0bd22264837888109be543c12d41ed807207b41908c591892314c9d380d1020a28045ee432183da00e4abd8c5918920c7e2e784e911f217a45ee889900360bfe474964083db00e4abd824d03d90aee1848bc4849b0aec17f85d3049a0c7c9d493b1020a312c5008bde863f023418f81d106420c9c5d98a0717210c9e69185d303a24ac4406881711d21edc64587430ba61e44265942f0a3e232a190cc27175e37445ed424d811a0c7c0688c4b049a2eca18fc08901a2302217fc2bb18be034416ec1fb17c90aee15d82ff011a0b743c885cf1ab62f6c32e8b9085ff023416e87910b9e27b400d81970c2e309c32e8ba285bb173c044801b099a2ff215dc5cf011a31445dc8c0f049b4ac4407889b264107b604d803901a2006c0a1cb2d0ba255ec27a85e91132226c474906f16660ed459a40399a9600e40f681fd14e600e40f681fd028610fc8b4819f011a29d42908a5d02ce084c53c87a91295091e9d88532828707b40fe8039028629ca122c4f50da2280a0a1c03903da050c04681fd06a2297453c85d31415050e01c81ed03fa07440468351148e29742e983d7028614cc9d880d114ce320452941438ba6023452e85c50a42050c95a873b280e294c9d481a707ea13d412241ed807207b4115c361146107b61158039087e07b421f831b0b9e023458c8a0b166107b68b481970a66173c0f6825b0fca22742f48509145d08ae01c822b14620c54583422b807208ac29980d1013508ae01c822a848b041c3a1824484570d442e984f50bd20d5444c889b201e4ea40d383f511d240142c581070e8608ac12292c9161d09161d2822284570bfc5814223864e4dec1c48387206209341dd89f105861cb4a8b4211834e383c0e694ad012e0c9468c41dd86122f0a0a1c16711da23cc4078879276e21d4571853b091217a4060841109ca130a01cc0390112050c0ee89f70ba20c245058bb6836b06d463e41dd81122f8c5ee931f0ba24cc44724189a322150a0a1c039028606240cac5d1032a4ea49d88cf703ba356c0fd41dd820a0fd42e88be517ba2f7c27a86d1020e17a43338743113223cc83792f7074a27cc2bf905b1a2e028c16e4195811206540ee81fb86122ee20eec86b032906d65d889c3185106561e981d117ca2f3c5c88bdd0f22348c18e934711da203c1db82bb15c506268b4843f033e252a0a1c03901372c0c1848b0e80730234068824f0dde27b408a801b017e065c0d2819f120e135404d81411b3a13940a18039180e2dc462c8c5318520c741c8911a8073174401c868911d222041a48245185500e60468c0f16f230c45dc831d02ce0f441088391007243620a1c5d10bd202a644c88e90d9d023605485a90b4616940a1808d152e516c56f408d82860234a2d80a90b522a52046c14303ba02a40c4897b011906262d185a91531050e1968089032a02a42d0901b1a95043e12789ed022a06940cf83668153077408780a92c8a0234557814310be31ea0a1c0a9021e077404680b30a660cb40448aaf2c8a516c0a1818918f50236b22945b065a0224464808d10ce179408c93a10a66050e5118add15920cbc56a412389ea02cc2e88899113623a48378ad715a60ed456e40a9821e0cb40448115015206d40918aa481530cb408780890ff6162c2c980a909ea1bbc0598ad715a62b745578ac91b26122c356874d11da041c4328ad50946104490340a9865a043c04485e7022a02fc4f681431232026c07481b519ee0c7c3fd859711ee1bbc1fc811d0c2a0e7c6fb907b2b7e07ec39b80a8813703a4286809b028107ee196808905be2b440028e551c623dbc7d787270e6a0d5c05a806107961a4478b810b04463f744008c791ced050e196810f01121bbc47b85d109ea050c2f48899113623a4802822b1b26091a0a1c32d021e02242f388f713da30cc3fd858b2d2604541b793570e624afc1f085930dde25ec1bd814303f6567487341fb98661bd41b2877f0642551cac3848482870cb404485e711ee27b408a87fb0b165a4c1b792bf028625ec377859325222b440fd8e392a8e050425f920683f730cc21981fa86f70cb408780890bce23dc4f687fb0b165a4c08a836f257e)))) (q (q (ReplayFast.packedGroup 6 0x79a06ec0330316021c04681ab01c201f45f280dd17a9062e0ee850d0425037663f8b96810f037404680330356021c1848ba2810f00cc200808d00fa06ac070808907aa07ec04385a7256a23b480290130f421c4c3518dff031508461c882c8810f173c2aa85a7010e084206ec0330802023403e81ab01c202241ea81fb0456173c3cd86e7047a4ad42828bd109ea1b44051841d0a1a121c06e877f1f9d08f62e785a711da401480987a10e261a8c6ff86ab0a0a2e4a115c5cf0aaa169c10888ed11e6401443a87a10f3e1a8c3898dff104e2c420fdc1fb006601f45f241ab8b7e403c9d48cf7034e0f642ca810d035638346fa80270c66025c75842178cee1a62109d3a3274e0f0427640e180660384109807d011210040fd92c911da2cc40e88bb7138630ba06ec0a30a1a13144a781cd01ba241a109c07d17c50386019807d01121004070818b03ba2f7c61581e78ba20c7462f8bb3165a0f4418941dd8a4633e20c5c03300fa1b9c04484010b9e062c0ee81e70b0216a45928b1d25921b6c2778d7c83cf173c61888fb184907760ee85830b522ccc0ca8db7160507762e781dd177223ec5d641dd85520f441f6831d0b9e077436d8d6712cd07765998c4703a213bc36a85e91ad24faa0c5c03300fa2f3c019807d0802062c2d48b0e831700cc03e895681c31cbc0518dff083a14346bb86b7196d01f63fd89ed017e164c0d2819f0d5d00ce019807d10be03840c58c57189208f45d8418b83ba00cc03e80e122d2065c8fa8105087e217c1098533031602242e785a309ee0c840f3418b806601f421f82130a6645a4070819723ea04140c54213806601f442f843f29a60774044821317be0ff42f2956d22d2067c8fa8d1710920f3c0bb809705764c7c38d88e11072073c1c783ad176630ac19f8b728427173c019807d22d247d40ee80890b4603840cb810510be0c8427a81e78c36313a0eec03300fa10fc377853301c2217c27a9169032e168c2e785e9113640148fa8105011a0c84185418b8b460d52070c401014a0c6203ec07d031603840ee407d8316038403e8a4b061229620eecbdd060e2ec20c5c0e10066029403e80d10a66023408381dd042e079c0c582130456096c95a88ed200a58a212dd46d174d08ae0528c48842f084c03e80e10066023408380d10a662f040528c67019a122c27b960f0316085c4768865094d084e03e80e100660294046810701a214cc5258a8115124ce446d88e9031629aa0f3ca61173a3044a368c1a83bb2a2c6388bc328da31a2083c0a50455038603e87f103ba038403e825b0066034429983f90ba6168c0838213031613d42f4861b1132226c474906f256a0ed461b418ba01e069c1d2818b0b1605dca5381e68427174c27b85e9113640140468c0d06164ce45cd41078a420aac083846b263e084c46d815f11d24ad42748a69074a4d4a083c2ab0ba6168c2f4861b150a2914083900f034e4ea41d287430b16584489342ab811a290c52f823d14c9096e019807d03ba023411541dd806601f43f880a5a89602940cf896f120d02961fc8d1303ee05ac05285931c69038603e80e101a21f7453d40e181c201f401985330b9e096c04482ab0b46229c0ee85e90c362264547881f18dd0aae019807d01c214cc82e80c125f2057c12d85210b9e168c45385e91132226c837886510f214f43898c730d460aac62889a317c90aae1558a8684b7173c04688a70456096c30d8c6484b702345d08c15047a308a115c3f90f264be49dd905d12060f9c07e82b3136d038603e8033011a17443f880e114f6303c4fc8c6483bb296c4fc8bfa8317403c0d3888c81372f7c0ee8bce80fb01f45d8803300fa0c2401c8bdc80fb00cc04d803900fa1744200822b1766168c0c5824d977227345d7422b806608ac126807d13a5093601c807d17bd08ae1848033013600e45e78033007210040eecbe5198a2f6a0c5cb99172a33145c7409b8072403c67b83f5074a162c68694ad07760c946c140398ff627b408a858b0b2a06940cf840f093e210c013403380662ec404d803314e64e6c5954033807207748fa808d045606a41fe88fd0ebe189434983e911960adc709818b16fe00ca115c1dd007247d404688fd07d20ff43ed90c70ebe0adc0c588ca8073026c01c824d0a66173c4b8889b101e579c115424d9606096cb36824c84b709340ee809b00722c0c0468b190b4614cc4b8889b10ca401498f8b310f522c4c594424d813600e40468a7512e2226c407880683bb09340ee825b27362ec212dc1dd013629ca126cb2b03bb026c01c85a303ba2da40468a5d27362e6a115c08d14ba4e7c5cd41dd83ba026c1ab4211911e2c3458b41ed87424dea0eec09b01a214cc2d185d10072026c2f5889911d206540d38b03145e2ccc27b81070e861b2c18882b4832b2ccc95a8b1a8137065404d86ef06c9065604d8039032a1bbc04481b5abce203c44d85a31ff9065604d843f165a168c04d91f522d210fc0cf819707fa534c37787950072023419389711132220412d874328e60adc8c8832b079a252c1f4410f87ea084204dc1b5276207b4087809b03ba314c2d4831f032a31220eec10f013607720dac1ed021e026c0da41dd83ba2fca0dac1d1011231640da8bdc83db026c595410f813600e404680d1049e045400d85d1165616a408781ed028e) (ReplayFast.packedGroup 6 0x7c62df854d0a9e149c2148ccc83cf02341f4801b00920ff42f287950066179c8b485bf034a067c1bf80dd22020f342cc82b30c66241c214854f0ede569c73884c1007e48420e9c01b03a61fc20efc1a72bc1074e0249473006623740e2c10f12a105be0248953006503762df859f09261aba024c0330092006c29985e3035245740f881df01ba05bc0e281e709ee2ce43a1876703a5079e0e280330092006c29981f103fa03441ab41d3ad220fbc1688ba2838b077c00d87e103be00cc024801b0a66178c0d4915d0e86148c2ba843701ba174c9d38105274603441f587b711e21f9c27086db0396295a06ec01b03be01242998033114e07c406e85d1038a2c2a06ec01b03be0124299803303e2074c0b7939b01b905be00d80490a6606a401985e3169a05fc0b78ccd0fe1077e0198049003614cc0ecc5bf0bc606a4291857522ba35143cc84910ac9074e00d8a7a838b16a40468a4f177e2e840fe80cf998217b2002c5a70b9e001412a85e88093006c01985e70092033c99b86c50faa071428c85091f9a074c5d786a9176d074e2848fcd0d5a14247e686ab189d071606780330bce4cdc3ea8049003600cc99b88af0d8a179c53884ff171903765858b3b28da2d0a067c049003613d42f3851901fe173c06e80cf03fa4e643d88e02819f03742d48049003613d42e780cf0bda226c40781d8819f13d42f3851901fe0d445388a47019e1ab40e240dd8092006c27a85e70a3203fc51780dd16522c0c35680cd038b1b447108a6d1c45037607f83511616323459d4049806634540e280490b9e006c06e8a67273e2e8a0e2c049163603760d3801b0066179c1d280dd03f61fc20d5d603282e41f2024c01b0fe200cc00d83f9009207dc0f985930232045c31986af038e0724ad6800f17cd0126046803303561cbc1f485e721fe01242d483690b9e006c0f3842901ba0eb40e093c50efa09d4141965303a506ae00d87f10066043c1b485550036179c1fc81c5035606940cf890703be22cc15987d52b26541c1d68249000a59520efc033021e0fe402485a90b9e006c0cf8907116634e40fc80c10b2613d48ce96bd02be12fc86b83cf03be203440788e911364ad41a885ec8093006c024835683f7344c0b781c881bb0034005817f0852253c495851b007e476a024c03306d2006c04685e701ba1cbc87f83e90092079c689801702de072429381c7075a56b405641e787f2067c48388b324d60882024c08d00661cbc1f487330e4a0fe42df801b0bce0034007800b02fe10a4357926b25ba164c2cc9101079a07e436082f10982540c28d8049007e128468e883f2ca62bf206ec03306d2155408780dd038b0714689816f0a4e46720e2c3f9033e504c459919d0b2607e206ec033021e03740d5cd1302de071a06ec033021e0fe400d80dd063a0da40468197034a067c48388b3056634e4ac981f9075a13d42c996bd228212dc78581ab22360d4475541ab866e3f02087c17f0852153a06ec08d145a0c5457f4087a2d247d40868907012e1bbc29c80868037006c8b491f5021a241c04b86ef006614e40468087a2d2067c1fe85e52ada534c8fa8795125601f41f481892abd01f63e6810328f61a5cae940398c7e27ca00dc01b0072021c03e8033031614e40708c3517522814590401b81ba021c00d808907aa173c01c807d01c2043c0d58a052b422e3a0d5cbd306122e92087cbab06122f5a06ec087003600e403e80330f3614e40708b25038a236c4748b0c8037037400d8039010e1e6c03e87f31746249c61340dd803600e40878032807300cc0c5807d010e00e406e80890a7206ac0f385d307aa07ec5dd95a1172d07ee1f785d303a202241ea831d03f64ce446d88e909961ee20fdc8b517d9079e0e88bc718d60b145fb41ab961221fc58b40dd8072021c2d3879b00fa00cc0c58539165a03741098bb28073021c01c808903564ad4476900507de0c74b1480870f1e0224019853900fa40140f381d1175e4d145ed41e7ac5209045824039807206ae04385a70f3601f401980dd8a722ccc5dc82ef254603720c5d3a70222043431981a919a60772043c0e1010e2e8c03e8087031616a401980e103560c245e741ab87ae03843fd85930b1630bc613872f0d5a033c409854c831700cc070810f8a722c6a070c01b021d021e019808701c22edc0d58bb281c3021c07085d303160c7401983d103f6074410988b517be4e8c29181dd19de079c5f1421380fa23dc6258349019e1ab452441fb810e00cc29c8b3103562cb20f3c3b92571062e046808911ee3022070c087006603845e381ab17950386184808d010e03840c541ab8bc64e8c0d485230aea232c0ee8cef0f2617041dc82170b3d062e04488f7183d021e03e80330a72173c043818b160616a4126418b806614e41848087810e00e45c8808700722c3c04392b5007223b4432807d03162f6a01cc039063a4ad4477883d0e9a0fbc01985cf07f227b408a824f032e06941ba8377071e08dc49582b305f100e695a88ed10ca01f4046808900722e6c58c8c050317033c9a0408781c2021a087c3a5021d03865f2807d00662ee401c87fb166616a41e8858b0b2603746288c6510da033c6ca40dd98a2033c356853e810f0234607407d811a00cc0d580870316037403e8309175101f606e8401006601f404480870316)) (q (ReplayFast.packedGroup 6 0x9ac07380290daa00e2014c5d10006059c014824d046a310201ccc3f0072314a073c9eb17c502a62e89169120e35740cb91f5020a16a42f38513013602a42d480f702ce050c62580e718b9050e11a8321189d03de62b8c4901cf2d9c84989a081532f7c5ed8bdd0b9e0c8204dc63312561094514877d0a9d008e00d809b01de1b9c00185a903aa179c159832d04d6015c0a180230faa0aec05486d51fd102a600d82b30dce000c2d48be517b22f7c4ab8439063e1b445e78fb717ba0e948e68c9e804703bc011841f0d7a171481a82af05ae1c1c3bd8d9b2c3e241c110409b856e1b9c00d82b301ce028c070833f01364e8c0d493a703160c9c6de83c107720884082811102be0e3c0b48219088602a40b782f51862335c61340a9850a0b144ef822881370384001801b05660f4c37381d10bce026c3ea80a901ee31446138c4b0da657fc3a682e305c23fdc72c94211ea503de00180a9067e174400d82b307a6074407b8c6518621b543c78b67063a236c473884b20de0b8c57c40f7800602a419f833311da40145b3800300360acc1e981d102de30bc19482e32bfd02a619f8be517c62f6c3fe83328137174427a80e100360acc00185a901ee17a42e880030bce226444d88e920de203c19180a901362b8c0608d3b042103de00d83e501c2174427a80a3000616a486b86a30bd2174427a88991136227c474906f10ca22fc19180f70daa1c04245930709b219fc4f340f797ca0d245e740e78006075400d8057028603840e580e70142179c28984f50ba20384a3f80030b52006c1f280f70d12174437388e920de0c8c054809b1a760ba207bc09721ae170439791650a92153c2c98527282603da073c5e70a261744070801b0566000c0a4814701820414073821901362b8c406880f11d2226c47a832309f6311a0a1ccf9274e0bb429581428397006c1598003066e025c197888b07a60cfc0e5433780ae006c159833f000607541768336867f348c5f283ed18610cde44583d3039717442d481d10bd2226445288e920de072c19142ed99f24e8c9d385e303160c9c2c685990a560ee41e1811100660e0ca2e41cb86662f946328c31188e317c3c7831d0396195c176884a8667174464587b709964b243a68bce865f33e44c193a681cf051c0a4810d0222039c4838cae865731941bc8c508653000c0148c5d080605ba193c1a9038d0c8e6ac8c508397072c42c834a843331645ee8a01189105be6328be31402313a001c01b0176000c00d82b31b660cb45878219166647d48b4843f07fa534c0828111021a067c48385d1165a0e0c04b873f165205bc59881e300a62caa10cc01b1b662c3c001821911ea2ca4479816f10ea35347fe4211827e1bcc0a241ab863a0842001c01b056602ec6d9800316522c3c2e881ab23ea04144d08871200a58a43388b308357006c05d8db3161e17442d289cd1665053e3ca85e10a462d440d181ad01b9000e24b801b1ffe053c07782b300060cb48fa916907fa534c08689070ba2025c0298a0b1655014e0bf8429021e014c0e981ab0eed0c7e2e8824c81e350e4078417184ba05c218cc5ab13650c4e2ea89f286230f1c6bf42f58b5a4c32178c0bb0665035600a80d482f716940bd425587460952177c60f15d90a163ba828485b3228427342d189ea139a164c7d709cd0b163ac8b2285330a6427342c181c638fa15bc32d01110ad62598cc6842f07f41d941ff87ba172a06bc5d912e9035600e849e8007006c6d980ef029e1e6c08e82b90bce1f5437381ff161e206436a87f91c6e035c00180d4829f006c15a85a90052313c0a7867118a1053e00d8db310d62f6a014c5a900360acc15b8db317c613d436a82bb087e534c8fa9169185e04140868111032e35744838029012e053c10b810f085224ac622877b0c09053e18e8c5d0ba2273c2d48c5702ce14842f48899113641bc2b0814f10f2137c27087490a7a123c246871d08750aee27a85d1003636cc5f188f918c90ade00d867100361af407783e52076107c81a86e70ef2290215acb29166205be0b785a300360f9435e90d7165505be0b785d100361af407783e52076107c3e6889911d22ccc39d8b0e856736cc04442ab827654fa154c5cf15790a0e280939484eb174430d419b83360b0465a419b83363c3a12dc6cd039d095e0b3823483c7078c4b8425587f61d84a84424d89de186a124c0892bce2f7211ec86f02dd08ae3d48d4e8443028482741a18342383210bc0a31ba9033e28080ce842713bc16c417b8ba24c820b7c5d1265d00ce2a281928037006c3f88049006605bc0bd895126fe012c115416f8066012443e816f003613d42f38519042e046401981170c66023410983e900920ff44d38221047a027c0538093120e53c47068329078e5454a4e81e711be108c2a7423d8232045c31983fd0f2a073c9d6955f084a108c17a80272c62237a110c1190066045c319804904422544022822b8a9e079e0f388dd28e5088608c8033022e18cc0b78049003602340e786c507d203fc3f48d8b0efe22bcb2496551d99084e00d804902de179c28c84f50425085e8fa804884271f347e2416f8066006c02485e507fa084c43e816e84274dfc05294d483cf237412b41d3aa0641f20b7c1e70092074c046816f07d2006c8b483fd0f2a0dfca6841e78092074c271816f03cd) (q (ReplayFast.packedGroup 6 0x4142f283fd2ada1e542f3948f29aa294c05e86d5024659546e08a711ce2037435a85251a3a0c34a5c80a72ca506d6008814300060cb400d823d02c210fc29985e507fa55b48fa91690bce28bc284827506c235740d8811712a2079c319810f0a9e146421282132ca906c65178165861e2c3a0b0cb3103fa29e20a1c16100222a542d483d30362288c0b2916923ea14240f28117036a2b6c2e88c9315aa41e416482b71136079c351801f101e5a944ca815f018256e46da8142836300440b08a950bca01c406a8ad70ebe189447e8adb20922b545a8867b0a4606dc17541659ae60586001801b00220cb411e81f105da00a40f8801b000624942e78947036205840f381c482c30bb4001801b124a07c40f18011065a08f402c8d4d0b9e007c15789bb09ee324c83c889911361a9c352906f101e4014af796a5132a1e7c0b2816101861c5c21d91f5020a046427089a70d921bb4aaf803b1ec106c600d87db05da000c49281f103c60044196823d1a9a173c2f384f50a32312461385ed03ce0c7444d880f200a57bcb52899902be3c2c2a790a5094206c2014c0591a9a00a4001801b124a173c2f382b30b7e13d417142b38006006c49285cf128e0acc181c30f17b500a6001801b124a0abc187802885db000c00d892503e2078c008832d047a01646a685cf0bce13d4595894720f217b459486a311360ba4802879f0e26043c68841f180220cb400d8003047a35342f28b3114f21d1c01c889b101e5a9464d815f189e0c3c5f181e703e2043c0d2819f116611ca11ec3fd0f9a58341f287c528621d5c11e42e9858202dc7c342e39ffa41e444d86a3101e26944ca859912c508ae1d28bce83cb179c27a822a8153421400d4011865a0794001807101da171c05485e10ebe004442f87fb22d247d43128fff081a06cc5bd90b50842132446c917e80231d7c2f087950a4642ac2b9849109261b6400883990ce6593c25c40a983ca01c42e380ed00060cb42f283fd10be338c3fd916923ea55b47ff840d1aba054489881bb216a010402680a90ed22dec2978421277a1b940cd94ab2cea2eb2164c9b1155d07960f2801f00360b820f2c5e507fa217c0f28adb059225641f182e194460b4618a8aae859314cc2e78a2309ee186c56a42c58c422aba15dc315176d07961fe85e5065a1e5400d882b03c90ade569894715b50ace53c894714e10ac67ff801a855f29e40f18a728553203c2ae41d3961e2f642d496a5132a10740af80c103a50a1658783d3222109b658d8c9b184d093654a8c9b15a502ce059801f0035092e00d8aaf273e2a52124c80714e50906b1c93090902353211ec5e5056108dea728950846b0eaca72895a8453173c2e98aea84232ccc2be8c58841f4e3caf38bc283975b0473841b187a60cb410795dd2d8a576cb52418588924a4403a81f282df241c0fa416984922c3a0a6d1cd089201d409f412f910e138207bc58709b1035600180d501122b040388d6f01190356038800301ee039c2f2812f1ffe338c3fd840d02be08d406a412f81ce1bbc07b8101025e095c0018ad4828716fc1fe85e50f2a5a5c4ec412f81ce47d4082916900e203dc2d3832d0aaa000c09784bd15761b541848123155e2b44077891e825f039c2aa91691aba47d408681050bca03dc2d38071000606c448c842907ee1b240918ad10a1a1eea091c23d0625039e07b80710006039c7ff840d02be08d456a8aaf06122aec001855501ce01c407b840d13da1fec2ca80bf283e179c3cd87d51ffe03b419687a7199e05340c28aaf28263bcc03b82a9075e09b455340e781ee1e6c0808257025e1fec4f6859500e2000c2f38add0faa13d456a80e70246412c826856d1f4610e4568841d11a651f2097c0f70dce1e6c091c0030bce2b743ea80e721a504060018a9481ef03dc080811180062b6a080c5e50aaa01c42e287a912a61f34a3d81030c3a12449de896d0a5d03de038800301ee4db456d40f780062b6c56e800309ea039c54a85a9065a173c03885e9048a23e444c874d157623a456481150496271455795a92d522a92073c003152a16a42e7807109ca143456886d1121210e42f48abb113227b48378881032e141a03ed36d00e301c403e87fb0b9a1bbc00182c9022101f6038807c81ab2afc1848ab2815317941fb407d80060b240598abb15a62b5c2e7807d23ea20c40828d4880fb000c55d82c901662b5c2e78ad3139a2b72038c07d00061bbc03880a92bc61e9c56d8aaf0482236c47480f68153000c0548ac102020232054c0030ff601c41688ad30b16164c4f68115065a170c4e0854b0e661c9420880a9138e2a5449b8ada81530cb44f681970ff6173408a83f90dde000c156891105f21d94364823700ee039c0d888ff070657d2038c7fb0b2a162c2c989ed022a0fe43778003016602a404681230f4e03541f392f913560e64880807120961b0c86b41238006170c9e4407d8112000c09191f5020a174455d8ad300fa370456d41238246000caf1893a8247000c0598ad70006173c047811182460b442f440f79b260c0a073cadd06062b243a6831d118102a6156824b025d00e662b81b5181900a6044904917b9008e2cc858f067a5a5a001c01b1b66008c00185a900360acc8fa9169087e0ff4a69832d0ce204140868111033e241c1c18097029213942e880a900a6) (ReplayFast.packedGroup 6 0x39e0478011181d02ce1d280b2819f0fbc3a68d24811f0014047816302d21e442e980cf03a216a41e985eb11320634001801101ce23dc566418d87de0c7497f88470d920a9c486418780062a7a0b4c08f0006001400880e70319058e0478003000a0044073882315ad033e0478003030d023e04780110f7d02ce0d3891b03f5023e04780cf0ba602cc054816302d216a42f5889911d2288c404824b124a4ad40f28aca82d3033c059808f02c607140dd8925038a58ac0b441c5815228620b1c0a9003601240b181c5286a226444d88e9101e4ad40f2826c838b058c02480a9002214242f781d31131058e02485d301525aac2f5889911d24ad4533408f82c6033c2e980a9011e092c51141bb8ba602a4125408f82c6033c2e980b30152079404785eb1136203c1268a2282c702cc0b1801b0b520124a1a889b101e5a940af83e50b821cbc86b83a50e0e1acc2a686830a4a1e1c4d4866f03e1058e00d80b303ca058c06780490ba602a46768b2882c702a451740cf816606ec0b180a903ca033a0ddc01b0092173c05481e50375058600880a9166502ce05480b3167a08440b085d30bd6226444d88e9101e078c0e295e72c81084605480b3167a05842e985eb1136203c0f196a51af602a40598b3d02c2174c2f5889b101e078caf38c572bde0e94107c0110bce1f547b741e3816605840548b2b01521f8c59840b382c202cc0f180490ba607140c341e3841e078ca1a82ff1131083e108820f113108460548971122a28c2107c0a90022074e4748194838b249402480a90b5217ac44d880f2d4a579c167939f156502ce12380b3038a078c56a41c58166061e0548a94816702cc00d9035083e001415681758eda069c3658c1882c702a40088b3314f64e6c5dc416181520584b688163009205d4492804901520584008820f145505d60548011153d058e05481610022173c2f5889b101e350a059c0b3015255ec2e985eb1136203c0b180a9009224940c34163816602a4abd85d30bd6226c407889920de23a412482110a12078c1da8b28816702a40678175009102a60b180a9038a174c0e980b3058a2b6a059cfff0165074e0028163015202cc48082d082d300446c9816915a502ce0548163023a0b640b1811d016614cc0e285d3015233a456941c5815206d20b4d0c9192d058e0b481630006001447b8ad6831b23dc575416981aa058e51180a9800a00a6415801a800b00a40028abb0093006c0018924800b00a455d804901520354014800514a5050e2b58be304ea2f72054c02901520ac455d40a98092035427a85e70a3200443754049805200445f240058bce00440b180a9005201240f287d5011201642e98b0f17c6050c28485ed1976226444d86a311d2203c0e992b504560012024c01100922aea054c029104202a20b1c0290e52174c28485ed1136203c0b440a9823a174c014808902c617b444d880f050900a60148939011200a405483f1065a06345118a950db64b2403885a9219623b43a884e5101e2b44b52899502be339c6bd418d87e2000c0c696ab145e1b6c3a890cb14de13943f084d3038908466248809165507c60d391d483cb00442f38912838b000c00d8a792c560636001801b124a28bc0f18a72815300a449c80a900063914038402195ae4b2401088ed031a2b52054c0a900221b9c01485e70a3213d44fe40a98562288a014c1b5038a02a4008808916661e6c01441bb802201c40dd8a7a838b004405481c515ba079400d80112c5631920f2c0890006006c492801118ca33c410841e38552579a0e2c0890152078c067c1c5002201c40598a9f15ce28ac11480ce83c701c4044801b124a173c0dd81b6838b00442d485a5167506ee00880711666598c62885a9050626520bac5cf002201c45998c592cc6059c0ba41b7802229ea0dac01115b902a600881b501522b720dac1b500223ffc0248adc836b00445078071016614cc2e788a70bda2264837801100e231444d18a7a82c300442d485a3167d0046008879502c206d404685e507fa02248b491f511261bbca7490211166007c0dd83ab030653920dac011036a1bbc04441b5836a00440cc81b700362b020dbd1f5020a45a40cb801101120ff42f28fff003e0f8c41585330ba2256414c8ac306422b120dac01101121bbc42f8199963207f452e416182c2066404680070756060c11b419982c217943fd8011036a30340b085e714ba14240db85d1192626c444c889b173641bc440880f200a24940e28b191976508c80994b30d461a9c35280c1018e030c389815f033235ec8fa8e712b720414244841d1242300a0ccc15f0e26004460689890bce1f6c5fe80131fa2301a009c5d10a42004c21e81990abd071600881b5181a058452e81b713623ffc5cd41b7802230145608d5f003620ac58c41b582c2004456087c50035058600880888287169c1208ada802300443ca85e5028647d40b0964500e21fec06a8ad70ebe189447e93b1211606dc0da8ac8836f42ac24893f722fd06d618e8a9515b60cb46bd8ad5031e384c38d90571cf60db473441618022050c001832d003608f40b0843f0a6617941fe956d23ea06d40fe825714e613d40db811712a2079c319810f0a9e29c420886a9126d06de0018143036a07f421f91691aba14cc008832d003608f40b0825714e6169c2e7819f23ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2e7c1838a62811f000c7ff8c130212335a046c00314c61c34aec408980060084807858b2036302a038cbcf256a2f92010c0210fe101268e881f700730ee489340298b7a177c86d897903d10086010832d003500860018be100060c3c53b401f8fe2006e89c85bd288e177c1f18755210e42143d180df0036005c0d2816f0126285403a81cd075a1dfc113401b9ffe145a009c00314ed004635586a9175d0016001815b14ed000e0088005000600e2008c00300e2004a002c003000a00a40094003800a012400981fd0006006c00f8a750b9e00840ea80110bce0d44044808d2cca0d2426688ed14e6401492190130d461c4c174810f120e00da046c005002607540fe80030092006c00f8a75004202cc40d8a7304ae0662044c005002607f400881d506a21b4427a85e700421e6c3ea8c6d14e10126002801303fa000c00d801f14ea008404482570b9e0f6c2d481d50022179c1a88a5314e623d4ad0890911da29c4b2a880f200a107492190130d461c4c0e58a9328a500860098021009200e4009802100e316a40088abb10d62b72024c00500530754b224021804200a40444021804200a6002801303fa000c53c8003000a004c0fe81d500220d4400d801f14ea16a401488ab2cc900a6002801103aa000c1a886d103fa006c00f8a750b52069c9d48b41074a041445981232caa027c0e64021800a004c0fe800314f2294c002801100260754001835103fa006c00f8a750b5223d44768879004229c40f2903514e61c4c0b3902a80430014008801303aa000c1a881fd0036007c53a85cf0b522732009c01300522a52009c0210052004c01cc8f701aa2b5a009c0291446004c7ff82d0802700a427a85e70022004c3cd87d515ba2b4c28c86a91792434a010c049007201c40448029002603540108aba809300e40388fff00220b7201cc029036a004c04483d500723ffc3f840398ba600a40098ad32b422aea01bc3f903e607dc08b81190b26162c4a040298026169c008802916660914009802900061e6c00d801f063628bc0088b33000a00dc3a1874d1636069c0f683172ca500de0018013036200a600d882b00363ffc0148039210a000c3cd801f063602240468109028500a600d8fff210a000c3cd801f0636173c2d3801114f629cc53884ff0c3617a452e8899203623a42c8873b256a081452940138092004c0478b3115b6047400d801f0a663ffc842960f005200dc5f1408f809204740098005011e591400d80af01522c3c1fc8cb1018e2ca42e28ca1083e40d43b687230ef6077c0e481f3044649fa063c049023a0014b22801b003e14cc28480130ba6336a061c3ef024a335a057c5a51a96079459440a9861e0122047c11d2776023c0548533142627d2054c08f05a215541f393bb25f241743c9830f15760fe41568cb1104a1ebc4598d1327422012047c005023a006c8428fff003e14cc0148125011b04742f3851900221b9c28496710ba61e4410c85e9006e22645ed86d11aaa366203ec3b903ed01260098049020228ba024c049022229e2024c07d144601f42e9801b210a3ffc00f966b14e233742994013800a004c08e801106a2004c01cc01115ba006c41582b117ca3144693817a8027004463281b7002201f40c34007855a0f7442a8ca505a500160098039000e012404785a70152030c06780130152023c2f380110072023400380050f361f5406180af0b4e0ab400183f90c4e01242e783dd184e142465d85ed0d46226444d86b911d2203c80294232026030438982db005a0d34a7488b30582241c666858b0b2a4c4c8218a7f2899030e01c808d000e000c31380490b9e0cc453340a9811e169c0098039011a001c0018627009202a458d80cf145d023e0098039011a001c3138049011e16a406180c7019e30ba063c0c3011e16a40098039011a001c31380490b9e004465085090bda226444d88e920de0ed40ed40c3811e16a40098039011a001c0018627009229e45338ca107de1d340a08a70811f004c01c808d000e000c313804901522cc458d8a2f19420fbc3a685090fd62ca2009c08f0b4e1e6c01c808d000e0014156800307f2189c02485cf07ba02a400885e7166629ec4eb8c310656142465d85ed0d461a9c352889911361ae4440880f200a52cca118d290182031c06182db005a53a445982c1120e33342ca80131ce23162047c1610b5200e40468007000601242e7801118ca29ec650850918a217b444d880f29b2057c3988203062e2de201cc0390006023c00280d511ee2b1a01cc08f1582039c0b1817502d202bc1ed80490b9e006c2d38039011e001428490790bda301435188991136227c474880f200a218495a94b32846404c5fe815f01821c4c0d094532b72300c208842908ce34cc5ae4175811e2b040b1808f01ce05a460680490b9e16a401c85090bda226444d906f11d201242e7801b0b52023c0f28509076a301201cc08f158200e40b185a701ce174c2f5889b101e0f6c11d94b3200a404c0478c070a6a4edc34a8635113223a402492b517fa301c38a85a70f3626241d28245041e1d2c422839282d3023c52e40398072023c560403981ce058c2d485d30bd622644748049256a023c5fe8169000a006c1568039083e05d481a41698b52174c2f5889b10ca203c44c808f0152092460382171809058e04780a91631) (ReplayFast.packedGroup 6 0x4aaa043c087025f2e240d04087810e4ab45f28b89025e4ab45ed412fa5a64ab45e78087255a1b9c36884eb07de04bc95681f317be07e66e193a683e7122c2ec85ab10e637245ec85111aa904be04392d3255a2e2409785b7031619845e78bdb17ca1b445ec887317bd04be9568bdc810f021c95687cf17b1021e21f81f3010e5b34956843917d9021e0f99169032e47d4082843f255a177c3e889ff2556040c5f68beb0d9213c42ea812f010d07ce5ac92ad03e607e45c28bf083f307cc354843f22d2357495685df0fa24aac081947b17de1a5c4f241f389fa125c2288b5922d247d40cb8105087e4ab4298841303e61aa43e8810328f6183434b842d1f1507cea828bf483e304dc12d41ed8b6a4ad404688ed0e26203c4ee836283cb1dcc4d741e38c16566a0efcb7716ba2dc48248af683b70f24016835c83a73ffc0d041cb862e056a0e2c2210f8e12a450441bb828608e40bf41b7880e3efc37b86ff1fdd06d61dd955c8363111c2268986835f11e402284328007000c56741ad80062fe20d5c0031099036e00180da8343000c2734199800619520c6c00324d106260019072830f000c55b417f800630b20bdc00318a905e60018c5a82eb000c56c4173800631820b8c003189905a60018c4282c7000c605416180062ed20adc00316e905360018b2e8287000c5f041238006318a088c3db07aa28b2084c0692931041e08388ff04860e8c3478c911391041e088812302862a740ad8109029a1b5c21881070776090c1f996150ee60b5c14b80030936362c0a485ff1505056e0888a9d020e0eec0ad84d704aa42520adc111153a041c1dd8fd311fe0ab454e81110246050c0a682d7214a04541f9815b2b0202aa0add27906a6126c6c58a7c829b2a74088821d05ae090c8dc8641074632420a1c0030a2e367c273412382222a7447f812302120b5c10e89c88247044454e810707c623fc301821d022a0eec7e99643022e263a088cc8711fe090c08882cb192a044e05b81372c39044654e88ff04860ab41f9811102260e0c1928173079a412c8dc861e822302dc51296372226587431b821d2372190414f4107855a3bac81d40a9800631842ef931b189e050c62b85ab02223174290812309164ab45f185d5188a1b5432b887110ca041c18c8b3125ea02a20a1c00318c2177c98d8c4f255a2f8c0888c5d024631142db86d50cae1f9c478952b26763192088cadb000631842ed81110bf616340918cf88223044428f812319f22b6a088c00318c2176c98d8c4f0916053459885b303a204440018c610f2217643ec88ed2592050a0a6c00318c24bd45db830902874ab45f141238006318409185db19aa313c0018c610a22438c001812318c214448a584eb18ca1b442c685db255a4ec45f1863d0dce30bc79d82e705e5048e0018c5d18c21f3c0918c64828316cc275848b09b2155c2c441238006175c3c88c610a22177c0919115255a2e2480b8b310b422f8c6278c5703a20fc4369852126ee1ee2091c00322723182088c7d118c9042632091b8820f0744245886510f21f642528ce0819b0c3c18b8b568193032457880cd15f5032606480cb169d03c63e880f102030fec93d40f18e164dca070c3b92441014e00183dd04360e9c08e862700a647d48b483fd0bca06940ad80e12a3232644a888d5223e368c15092050f95038610d81830ef2235414e40878baa14844ea40538006056c0298627010e0f7410d83a7023a02cc39881ff137e3284962968d297e5a14a4881f31352504c34392f0810f000c9d183a704365a3421f87311979014e08e808e8077000c06d8c61165e0384616803b0dde36cc3fd8c63176a173436883ef22a21ee201dc00317c2316c0708c2d165e036c63085b518160f4c0e8808707fa45a48fa85e52ada067c0828d1700760e0c00180970baa036c6308c0b1b823134029825718a9021e0018be101b6318462d8c630faa175c36989b5011a56840d58bb50e2631345ba80ef2a0e1b9c621814d01e100ee00191690dde47d40868907012e067ca6988d507fa1e5406d808707d2062401d955f039e0a8c0b8815f04a22dac17a8b8a81e310e47db40e78bbe26f407087c7044205440bf8383199503560d7847110b9033e00f85330bb6171c2fd93a703524e8c0688ebd0772033c9494039803e14cc9d380392745008600f85330042176c2de85fb011e4e9c0d493a301a23af41dc9293224e033e0798075266a530a010c01f0a6610fc01080b3800632f2010c08f003e14cc9d3800325f205ac82e801f0a66320c079815b29861dd401040af896e497a052ce1d014a3eec2308f88814b1194b3e4021835a01d42bc401f80420eac0bc801f1056484c9ac83f92036162c57481f8804300842de9447003e029401080b30efe16f400f80af1b0a007c2aa85df07f227ec0fb80c719f64c3c34581bf0906012c86d40b3804233ec010801f0166027c063c5df126902ce00f8021039e05dc0b588b313f502be0108961003d02a65db86ad189d0226001815a8043000c0478a770042007c05280032b562ed2010c00300421ecc0448cbd1519023e415801e8043008400f4089803e20ac08340218006318424c8c62803f00849b8801e8043000c5f08021075603c40448012811b55a43cf4089800655ba010c003004202240468c2114c630041f6808f0006)) (q (ReplayFast.packedGroup 6 0x1c6c60183ab0e2606345d694e5018e055a0c6c16915a24b4c61281b3031a31120d9cb5902d1069e0b48ad1288e163467c418d82e24d34593418983fa29bc56880d103070c3c5ec41798b72511a0b8c1fd14de05c418a8fff175905c60b4817102af2f64187815682e330f40b88c4502ae2584a368bac82e31f4c0fe85170bf902263e6808882af07f453741538b1a5afa0a0c5bb194e41b439183bd0d4103ee3e9872f2ba622e4b5982530bfd032e97a808e818710c4651842e81674ab40014099a5e60382029c5bd21b607a4aad8069227d00de28881b2803b028c22588ac800b000c00e80530f360624002401d803a02640b080531962000c0028013006e328448090352c56058c0a6926b0ef61db40bd81670166445c0c78e5e816740d435e83e51962069c9bd8310806f048c0b88037019605340018013016603ec88b81a7018605fa065c037013205840298cb1055a0fe441585c9102a24b466c837d05f100de0b88123003a014c01b93bb1a2500de04c81610006004c0a680cb016600dc88b80fb831a326c0b14037806e058c39883ab29ca344a059c1d10da217643c880030026203440b88e920de4d1c3da962102fe050408294e102f100de571817b0e5e00da00ec09902c2014c6588003000a004c00e800f1682054c0ab817f09f202cc2f285e3024605e4368874d02ea00840a6818302e2146407d80cb1c4a47fc7114183a06a1dec0e440b387f202640b080532c5e32c2029c09902c2000c0c1814d002602cc0298d6d0bca45a4449881502ae1eba0c1c003002602cc3ca809902c20fe40ea81e1031a53a40c18235222d078600183f902ea4e8c0bc8013004205340b18173016625f44a8817103e2079c08740bb831a02ea029c175002602cc029802103c207ee21f911683c306340f04053802605e40fd81630132058402981ff8396004a0fdc01302e605d4010814d03f625f40b841fb8b7e07c612b817a83c305340b98d5f017616fc0b841999abe05c2029c05302e9061eb2481870332374a0e2d09b213906ce0d680a303e2051a0d5c20b04be081a0cac1952d6a2e1a0cac6ab0d522d3a0bbc11d00410456682868d009e5ac2075d55b245102ee0b1814d02f641240b9409980060c5400940038006065400181fb022a026405d80eb022a000c0d093a3274e0ee41e181ab021a0712075c14302e2048c0bc8d97029902ee05d81150341026608a80db0f2a0ff40ff817722d20bc41f180eb013206cc0f0834f068a18920bbc1150342004421f8177051600ea0ffc11529a6068204cc099099d04fe2d8813e822b03bc0ba826b0021000e00181611b6605d2001c6ef022a07ec47b89ed0006048c0bc8175275206940cf817f0eb605c426a8df083f7036c0b941f38836490a0d6c0a30a2205220ccc4591bb9062e78596991bb236ea0c3c465073505f656d8ac10e362b5209fc6a91b2104f62c791d681d334f48a540e781460042069c08b012e04f409d8d210e9d02d63e992b88143031c4fd809d0461026602682e48103148c88e400381b61f540c580db0faa004416f83f9022a05f4825904d00060ab417c8765211e068415c801103fa047424b80ef2d6e278486180811cae3ecc7198deb00c202d401580a101a5000e06d87d502fa00440fe80e7017e036c0b9904b20b204543fd89ed11ee000c67b8e09123203a409f851501325052001d1ff030e1aac0018fe282fb036c3ea801103fa244448689e901ce0ef4847941f1222036c3ea81991f6e05340be8823087205e20bec1730faa061c355817d0dfe3f3c9218ff111c612d445f8f9d08aa1c020ccc6d1024506560b08309028505f60b9814d024605fc1ed86ab09e20fbc4f18700814348043fb40818df63ed437d845d1bd9016e02d80808023004405086ef032a05de8fa810d1a2210fc0be8177007506563e381aa8143004406d80a101a21f540c5c1ad0dce3fa2050c1fd0022036c3ea80a1007602ec20080e783321b1428984f11f99028600880db0faa07f41d580e70142073c80881cd02a205f40d29291120e345c26a8605238e473c50b40a1849e02840d540e78022036c3ea81fd0a2613c47e240878b1a4452008c0112d9a00440fe91f5021a45a40cf874f255a241c96988d511b20ff42ef81f30fa21f24a18947b0c1a10b4b3a919b0cd601343e340119712039c04392ad0daa1b9c5ac80a90d8a00447ef40e7971226f40fe80e7031647d48b488d9021a067c3a783830fa207ec302418b83fa07fc04386d525ea4b4c9568195117622f4474900506462d64054818b2c522d9c41b8b18832b07f40ff80870daa13c438081950d522d64054419583fa07fc27880e7255a0c8c476900516b202a404386d50e020c3435186a9040636b4185418b864613f43548701117a40145b381951659039e04381fd03162e14073830d040507f60b48087042247d40828ad1087e2d6462085d503fa4bd4b668c3d134221c4802820e83fb05a40fe8086842305a45ac8b89010e311c96488ed200a0c2410792f51759083e6228c3d16ce2c9a102c9bd0bbe16f465981771a2e265a0ffc1ff0cfe02844de92d3255a0eb43e38dbd17121124b3a90a50542151c891878683ff07fc3408203a5a6021c95686d5067e2de45b28b8916de21cc66b840316e507fe043830d16d907f61848bac83f7591c6a041f38fa2) (q (ReplayFast.packedGroup 6 0x23fc0d782431392587c64886870d7502265488fc280ff001c18b8aa480e3026c16b86110199019e0c1853280bf006c01f94ec80b338a470c820f1c35014600f85328097012c25b9112809b079c0c18ebe80630eb400d4007809a177c0bb8007023a1fc406680590a6601441fe91f522d2067c9f194d51aa240cc0188b85032500c608e80070fe201340bb80cd00b214cc0288b85000e01342ef811d02ee1fc406680590a6601441fe94d525a623541d68031053a0b5c9028cf28063001c066804d023a1fc40bb80590a6601441d681cf1aa2177c1fe94d52066017c10f80310fa2019a02cc5df274606a49d393e31d7a0ee41e183c500b20e9c0388193038e02e488140718b6e148c97581030b3d01669d183c507864e9c0d485df298654940e6802702a6029c05e9033012e07740194051861e001c026817702ca033402c83a7023a1fc410d92d300e223b403f805117c604b4965407f96b2013202cc007019a0eb4003804d02ee05945ac8555019a4b4c2ef830f179a2f8c038805911da23c480287e726aa490c5ed86fd0de2335437381a7030602240928ec480a32f3c5f18be507b607b2026c007001f0c3c0a14007800a27ec0638007013a0eb412d800f01ea04b46d2400f826204ac702400793f6045c1fc85df03ee4e8c06389b925a605dc08e8b59000e14cc0078185009a0144a3a849d007e01fc04dc317062a2d2a03fd05112fe0b5a028c55900a201fc9538edb01271b445bc407f8fa20402028c07f02690136003811d02ba02cc00d83ab00a2055c28b84290526077a007c11d000e003c66a8093009a026c83d91890d16135c20482ad01fe03240ca8e068137003c04980070136120c02781cf07560c5c0ef404d801e024c0038a4d0d0a026c12c815b009a073c3bf877d0bfe11d4222404d800e06fc0b6804d0402077a0aec0b3009e264209ac1831b4103d612d8d8c800f05dc08e80a3000a057408e80d10a66177c1fc81f7018e27ec08b89b9026a04b40928315062e2bdc5a585d5055a001c1ee82252a76012c07a82d516de1a8c2d9853f0916218c8378af909b61b240c19051051e0d620aec11d014600142ef83f903ee065c068853325a604b418b8af716ca2d7418e8161071e2d645bb815d02b62e1488d8b7882c3047405180d107f20c5418b8b4b055a061c29980050bbe07dc0cb80c713f6045c4dc812d16b22ddc0b0815b0a422b8c38d881110f631da0b0d2d316ca0c742ef9017170a18cc4a7892b16f2060ca3a93f12236382c19a8df882bb2b8c830834082b70c5c5b84153816e284c08d413b8bb642aa09bc0a7003504ce0a980088247018c1b888d081df47344b9814681b71ba4458953881a7177c00940bf8af211c407440b39dae3b041078eb6812f163469e92a50011022e2ed85ff0bf611c4a86403b8b6e1c22011c16716ba2d9417a8b70803b176c043838501d1006e00e81c10386177c8e881f7077200ec01193710b7a006c06791268047070c0e0801d0076177c0fb91d1011653d466a9113012e0eac01140a3819a02664e58a38812f070400e81c30076177c0fb83f92bc9022e0e181c1003a00ec2ef81f707f24f8c8e8403b8bbe07dc1e091d1012e04ec68b808702b9008e1e183b9013100761d281cb002602cc0bf83390116025c051815b03820e3c1d58163004651fc01d8143037600841f681230bb21b6c1b987430af200748c591bb0c163d3411982771de9008e1d581cb0026036c0cc80b3067207040e1838f02f6008c07780bf0b7e1d3c10692fb2bba06d2011c2ad0116025c05181c10386008c06981b325f60eec1e0871f2b26153c09b90d10369034e15681c10386034c09982aa8167072c00980b302b60584182814284531144220400188a20002046c463011901fe03f808c844f13c4046422388c20232110c45f0119086622e808c842f116c046421388b20232108c4570119083e22a808c840b114c046420388ca02320fdc2031f49061e84d818681430e9c05041398b6204e20b5c16b0409076e1d68b44835f18741774199815229e20acc56902b105ce1df81da829f19140d7414da39a5a9c05240bb8c8a385a010cb8300410226270858509b900860018013011200840ba4089829a000c00981fb011205cc0ba80bb029e06620bdc16302fe05ec4c6814c84171cd430441a3a2ba148c28e40dd8a461b648ae81a301b9081e3ac8cfc84073a3c2ad8fda83fb075c50c41f18b720b5c6c084c683cf13cc04641e18c02452a0b3cb7115ee059c5ae41d9a1d2551a0eac1cf034107163e980da83670e0c58081448363096c0a440a5814a121c04641a7a39a06c20c6c4fd0119062601690a524b212ac8554187a0ee46a417c4183887202320b8c3f9213607146bc914f2a5105a661990f282af12140c3808c821f59d40464103817a276a046c169011a311c3e88169011a311c2ee9319020a05c459381b3188a16d43c781d102061b24b6694470bfe30f42db84e5187e122c07d81a7188103ee2908d62811b0234389816902ae07f45378ad101f631140c4810f018e060a046c08d188a03ee0b480fb02ad02360c4818d188205c459385b507b60234612816925a62b420c6c15703b22b420c4c17103fa29bc61e897d164d055e0b48171164e30fc2d78189188206cc62283db15a24b4c612808d15a205a461f81b3188a) (ReplayFast.packedGroup 6 0x22e318862f1ef901b67998fa50cbe09bc74380db22f500f607380ad08e211ec0368fa5011611c401a801b00c23d7c2bc8f7901aa00f4461876d1f5503566688e8680db11c4782406181aa052a01ac1c101ce00d40e58649243d00d602280350ca608040f040358382039c022806d01ce096c0a780351e0e11dc0928f091e1500d6073825b0822006c01a806102be11dc0928f5d0df23d8a0afc1c101ce0114036c01529ea05ba01ac14f01ce096c0228fa502be39b40de80091d0e021c23b921f015e40340368e1b1f5600d4799415f81ce096c0a78fa5008a006c0af94ed08ee04947d086f91f4d096e022806f08da02b200ac00d002a02b212cce6d1cd6083c7394255833229ec5178a67269a291a01dc1bf00760034664424b824e40da110c4eb09f229c20e1c52304a904960ff81cb04b208840d1820904b602940de80e90eda04940974035806a0dac461412f837a070c0e080e70082284c0fa8c991d7a064a092c1ff03960964110825b014a07040de8125040e039c09781270d8a092c2c882cd058e0d1c1e683eb03ea04140038a7119ae29ea12dc1a30ee6021c4654259864e00c4a9242578efe068a110c04f118d02de0d680b7028d084e1108f811ef2084c7c4422184423e841078fba844308141108fa4820309cc1408f0c800b04040024145828a00120b1c163000901260248004833f067c002408b8116001204bc097000904ce0998004817f02fc00240098012001201dc03b000909568fb8004827704ec002417982f200120ecc1d9000907c60f88004803b0074002425390760012128d1ef0009093e6c48004849b2df400240c381860012104c2090009045608a800480a7014c0024037806e0012125d0e3000905060a0800481d303a400240b5816a0012124cb850009091e684800483c30784002424599e60012043c087000904f609e8004835b06b400240a181420012121cb5f000903c60788004819f033c002424197120012014c0290009031e0638004847b26b4002423b9326001211ccb59000908de4988004846b33540024233994e0012118cb5b000908aea238004845326040024225933e001210fc9fb000908365a3800484171a3400242019b0200120ffd14b000907ee949800483db4acc00241eba55600120f4d2d90009079e981800483bf4b4c00241dba3a200120e9d0db0009072e8a68004838f445400241c18bb600120dfc5b7000906ee2ee8004836b177c00241b38a1600120d7c7d3000906ae3e88004834717fc002418d8bf600120b9c5f9000905ae2fb8004827f17cc00241378b7a0012097c5bb0009049e2dc8004821f00142ed8b5b0ee6068a086c6d10191024e01387050cb25932041c12f000901763058432808f4cec0024001800a165c2c885fb0b3a166c4c981450a22011c0009127078a44f2023c0050b2200040f481eb008e037c0d74001821a017400285970b3a166c2c885fb028a04dc3c9851113261e643cb8d1d0ef61dd41d583ad024e06fc049816b00023584642808322de2242041c02d0b3a165c2c8859b236632fc19d8d4680031e643ca940f190a358414a80832a7222dc1c580070001024e4978d6080bb001408685970b3a166c2c885fb028a14444c9805d000a253c2cb8591005a166c3c991a3078a031c89e956d223e1fc202ec005021a165c2ce859b0b2217ec0a28511132600b43cc8797078a1e4c1e48d1d00ba07340498079089e1e1c087835904161afc31681db04f2031c89e94d5223e0af45a5410f8f2e0f143c987410c164e8c83d4093839e07340a880e50a6e013c1af819280bb00142cb859d0b3616442fd81450f2e1e6468e810d014e11c423b810f012635844488d3f1a5a346c42d813f00b905ae5798a3516c625f45b040938f2e1e4c3ca8741209635ac6b08d1b027e1e54049413f84f62242087c597078a36c40b9410d800a16742cd85970b2217ec4c981a08217001497a808f03a502260fd86ff0111041e0f3818d14e10396241810e81b3421c00240d792c20012065c06f00d64cd2062c1ab0efe0066428827f0031004e3bf8db904ce09fc13482111e490016002801280fb412c0db40619ec2053c7ab403987b64d5447188bf10d2236c83788e90d521e3c2d981d1091613ac36885d9027e410c06b92c915f24c1c419870109b20314107855700c2042c4018228801f02e40834005800a003a001c039000607fc01cc039021a033c01c8fff021a0b8201cc1a10366032c2ef85bd007205ac86d81e901ca0364483807c836706840bb8012835f16f41e283bf12ba07a2024c5bd0bbe01220d3c4ab009e1504b33419f813a031a080c6690d224a9c8ad8e99020106562888002805f00bc932924c830f369475b82111d8102f605e80b7099106161088fae82ff3e3c7d582111bc5048e332812282f73e046eb82111f4105d62b292d0828b17d468541018f8604048c0410d8a1e507c076840d077205240a28041021a25720b6ce170a8204d63058135002a42720b3d10500a905967ea8fa70432377a0b1c5db231232ac00441619bbe05767c5808d1fa9056e6ef8f8b04223e9a0a1c2231f1504d63068427092904c67ee82031f8904ae7c98fc50446379a092c58b0b1a4c5208ec02b0fe9040e32d899d0a9d03fe70f8eca8027000c00940f589561502064cadd02ea5b340d040b98746)))) (q (q (ReplayFast.packedGroup 6 0x8ac0ef82d700e2011c0d78254804b03bc03e8025010e00b4847825d295236fa016c25d004a00b4051808f055a05c2051c22f19fe08b2016c08f005a0eac1a1953505c1005600a80b0811f01f40344025810e423c0124087a11e09748c5866d0d22191c0624081824e07fa034c25d014500de0d981c6804706f4004401b8022039c06a80a5006e0eac1d695dd00fa051c0ab8075074a0a240d6801b291a008c0c586fd04c9008e00881a3038a02a401b83a507560eb4073814700fa06b406a8157014a105c00d80af071e008a00dc07d0022035407380b7028e055c03a8087034600dc319877b049d002607381b50ca21fc400d800900a206d411a812703b601a408281f7078645a432881df067e4f8c08d94f501c6038481986a30d7a05cc2728007033229ec08887ec803706d40fb83b903b6020404781130246029c00d80e0814f06d432880a70145048e0da86510fe1023e09b808f224d04565f18c65189e25940cc40818102043e0da8650810302040518179014e07a2083c22101ff049c0b940a1814206fc1d5942d0c46404423b81728143060431183ab1b8a030c10d80a101fb01f43f84097812e3b5a01bc03700f903be0da823480a7014c02087c12212076a00bc1b5221202ac0fa801703b100061df800081db494492281da8077029401d815681d3049c0c640db8f0e467c68181da81ab03540088257006d02be008813701da07fc05740c380fa073c02294ec8177070c03e893d0f820392057c435235102b609381c681172a8c07e81d280cf0014056829a80bb07d40fb83f927c5007651e8a3f0e3628d2006c00d02ca0074006815a803b495c6ef8011001a3e9c71580671cea0174045877f03a63b640e7801c8117191401ac1eb006a063202ec00d1f4e004402e40679aca0044027805d8382019a027c1a701750036027800d08220582027c66d229e49440ed400d809e3f5402e800d009e02bcb53909f0016599c09d84ab039501760278f950cda494474296a70aaa022c8478f2f001a049c057805d0aca3f8c061869104ba048c3818f990ef23e6a061c64725123c043818263024501760e0820709224e4474c82c2801b013c057808b001a027c0a18f82801b341c0e0805d01860034005909d057e182c21690bf022902be6ba8d310c8a2532045c04f1b9e37a4322866d01165034218408b8c8a3224b53909f001610cc09d84ab021d013e0278dde810715bc041867725a2017484e800b0185020e09384ab02e9013e027808280bb05b4867404f840619fc7de804f089a38542268f4125224b4468389731d223f8c25b8e5100c6059c715404f84063ef46b281c103123c3c13e804f037e148c2cf84ab026a10c4006800b057d013e680908f1e8202bc71581c10aaa359409384ab0b3e15942b38fe31d220dc4031882d105e202c1c5819d00aa39d4728804f00ba453a041c67f02b9020600881a280fb00440458241010206fc0b981bb01062884022843100fa035604580830482478a067c52302a9020e0088083028d02fe7e28de7042e3eba041c08b0022052406780bf02ae068c3bf81b10105033e0df812724bd022e00881a30106022c00880e7019e1dfc0d8408b8022022c05240cf8022051a05fc01102e6070407740bd836a1dfc0c640ada1160bdc11486e681230a7c15283a3211502366f38fdd011a3e4a030cfa900c23e32008c083032a0042042cf93030a379a036cde51fb608647d6403380663d7a00dc09f003606bc26b844b0122006c0438a2104261dcc88e8084803706bc26b806d03aa4a6c04f80a500361dcc223925101d1027e048851680db02443bf851702ae02940369646813b369476b808d1d6d025e6d282191d81024600881a08117039c04140858a66041c0c18fa08077020468380570a4607040df859f026a10c470b800b00750206862842d010a10bc305940d02ad006e0bd801b1b9a08146e9406d8396341c0a640618422378201ec1790a2d00d6093842c803b04a40fe401b82f6085c1118f788013005421b81c1024e08d400485230c9624f404080570035002607381a9003a145c0678008806700f47b440098352005421b8035266a072402080090b32025c02b81c101ce00cc06893a3274e0f0ca6194f502a640cc3f8403d841e3d6201ac0e7006a068a00dc1c1141215a41254015802a024400d80a7013a070407381a9274633e49d3801d0772148c0a98189201a07ec09783ad2a49006e00a80a7012202740e080e70036284c0d493a7040e025c08d8517017a00f43b186bb0fe100f69d380e7002a02745098091014e06a404b93a30772054c0fd83c513de0c040ee83ad2a4a00f414e81c10f0e4e441ad8032807b462c0d4857900121dcc2c681ec806b07b40938516803700540538034802b0054030803d00da19fc00d406d80c200f401ac08719f100560e08061007a068c043801503ca006e00d9525034604940de80bf006a45c40db4035813e031a00ac061007a04f401a812504a2021c104801b01ce27bc00a80ad26be058cb0e80430392022c2b8918b020e3c2c7b38f3901fe01b2045c1a3010e07042b987731f49018600d94c3274d00f600d8061007901b61308af506da3f6a030c0412a4900f60d4803501ce02b423d84710036072401e9263011601840368f5e80c3039c03080ac8117022c7bd863b1f61) (q (ReplayFast.packedGroup 6 0x245c10f4003803608e40cc801f00220f3c1ea823714ba516c001402380360084008803914e1007e00d8021002229c4012801f145e08e4011402580360094299402984860662012c01b004a008400881f914e100961f593a2804700e40cc4021803629ec0d581e7044a006c1248a2f03321e3c010824500361b2453a8a73002229c42d981d10442122ca3080fa803b014c04e80ed030d00360da824d0019004600d801103be288a008c01b002229ec0938046802306d400d8a6701de00749a388ef11e21f943f380110ca200fc004401180361b442ec81970352004453a401d8036288a008c74d044e060c07b85628003000466f400b82421d4a004c0090399000e00d81b500061a3c005865103ea01740248ebd005203643d78191012a01d403983a916a5002e00d868f026e30cca4591450116262ca09815122621ebcac383a900ee2d4a002c0050346006c015800b000a055c01880110a66084c02280ab00d61dd40444011803600ac005800502ae00c41098045015601ac0658132800b00941d68003003600ac0058011012e00941d580e5075a57740118005036a08e410f80d107f2031c0fb8517009614cc2148127095600b455681831ba63eac70d812900390096002821f0036002c0158011004a145c0728023036a00da012c01b0066002c015801101ca012c002809f01ca12d4308801b01ca12d4038802f0336009451940338036002c015801101ca012c01180050752027c09384ab096a00cc1dc8041007604fc0d783e92c3e40bc4594041877a0ee425a84ab07460ea43b8823307d2389c0f8802f01e204ec14391ff05f500ee072809f096a12ac09387810c9e00ec12381b5071900ee8a083e9133602440a040338036039402580331a6e024452084b5195a02d43624033a7f240ec8a0401180360014005802b006202c41d4821f0036014c08c9109231a011412c8011017635ea002c01b0066001401888cc800b006c015800b006600fc04f93e301ca00ec2199181000a18ac25b810d1bc23ea4716811d1fad00ee00d8033013e002c01580e50956049c01f81b5004642ac2998015074608f40c689d90dce04343ba81ef17d201b2019c01b006600fc005802b047a04343738de11f5208647eb4033803600cc01880b1051a3c8c28b8127007500ce00d8033006235ca019c01b001600ac072803f0192068450f87b3096a12dc373912902ca38b4019811f1ca500fe1d680148077011c373402f896a15ea00ac0cd0029002e005801992e64a440ed401580360262005c01b002a0eb40058019005e2474037801b2ab6094c0d0402f801600ac01d800b0101006609e800b803600541d483ad0a2e00643ba877b00ae00bc005818f007e01040218599092612b4257939100f2014468f809280a3006c0758710808700541d68019003607040a285670ca235ca020c01b0a2e12d425b84ab03e100fe00a83ad006b006c170400b803600541d683a90a2e00643ba877b00ae00bc3638035001601d440e40358036006402b8517038200541d680371ffe06bc1d1909d03c600d42bb852b01e6540a01ac01b0a2e070409384e50ace051424484af132e04140648c9d10a500be09381c10a46589c36c824b13a2270200ac02f0eea00d401f83ab0036015c21b80150382145c01e80dd0082006c0e08327035201744ef81928083006c0bb8a38807f00d4552803d8036001428b4035838203fc00d802b086e005401d402f803610dc00a81c1005603a400d8517007500ae00d877f007a068a00cc019013d006e120801b03410036006800902f20682006c00d017e04ac01581311bcd00aeb5381c1046205ac09390c4801b015c74a802b011a379c7ee82191f5e00bc7f6809f095612d425b908f001a38c47a4827100c620a441790a30716085402a8f171caa080409d8972805f379c10c8faf00ae020a015c041086e021492b8e9500ca01f46f38e31005600d4299803f1fda15643b78e6504ba3fac0178f1721861c3c7a4928500b500be12e8de70e1e00ba01ac645038200d2020c041001642847d7404180823ebc8f096670956015c09d96a6808301f428b8085024e07b4b53403f8ab63a5201bc4b703f6074c1ef80f5056900ce6f086ed1bb9008e6b08c85043234fa008c0b300460394109801104b200cc0ef801305c2068405c8d72806703941098011006e00240358051000e28bc0eb805927e200fc0cf890700661fc201bc169021e35ca011c21301ca008c0088041002d00ce0718516800b0c5c120800501a608d2002c00500fa0c5c511402581ca01f412e80868033049c0f6401380fa02c2002c127006e006400d802504ba0014a3a803301ca430c0094005803209740028033abba028492c40058032009412e8033000a010c07290c305f9010e00d8042800b009400c801b04ba00140728043808600c401194ec8067006c03440198066006402f81df0939017e019801b024e0974034805f055a00dc00283f905f5017e00d825d013603e200cc0190159004e00980848033097401981b3004a006402f808503be06942a9801280bf049c05e81cc8033049c05e81b304ba1914348866f003100ce012803300be055c25b80e480bf00cc00d812704ba008c01b805e806703bc012802d004600c412e80c3020200ca043c07101f100b60728157096a006c093825d0006) (ReplayFast.packedGroup 4 0x42c1704001803a04dc02382390002000c005811501ae0aea005c00300160c545d780d70051002e00186d10bb2122c00583b0803b04dc02382390002000c6328c5128da0c3c5dc80d717c9000600181b5003604dc0b981770042000410680370039003e001800f000e0322007c01f004a003a014c303000500960da80030047001c00bc2350341003e11c800f002e0062007c01b0472003c29980178006006c9d8807f000e2b6c1708d731592284c9a3821d1701003e001801b00fe001c01080010472013404f801705c235cc76f800f0e9a2b2200bc1b5024e063411a8773002e340cb4a4017803606d40938173046a025c05984ab008a167c88480170ad207d2010c01b036a1394083401f952a004600380038036000c2998029036a006c00f8a5d004217640018533002229c4b1483d511b656844748a53268e19440dc8a66803f006c010801114e2007c53985ab004606643548039145e0f7c0fd80c10272218c43488e911c61c8497b40238036000c1218532803f006c0da80030a6600840088a710a46516c0e58a2f013e16cc01c81992b7a1cf4351820b082211a46d3857310c61d0c6974003803608e40cc8023145e04dc0da81730022027c00d80210da208e40cc8023145e004453885b10d52175c2aa80030f42568446d8a5320de))) (q (ReplayFast.packedGroup 3 0x5c0094003801206840da801b001a049c11a818d00a6006c00180ab008a4634aad8239000e1de42a78d0f025a05f46bd8dfa801b06d414840078036000caad80ab008a04b402c40058006001c0da8017000900260da80030012008c00240098012003400881a0801b06d400d8079024e08d40b9908f2522427c0d4803d0dbe2a92004c01b036a08e4004800f00ba07d40fb865100f63af403a83c50342009c11a800d0926092c00c914f2212427c09d852901b6033c30580fd002a26143a0400f836a003c7ff82350ca203f2007c1b5003604dc0b9809f08de11a402481f50ca2036406f810902350006000800e8017) (q (ReplayFast.packedGroup 2 0x1840bf81032096466c11f817c801b06d40d08127031a1de411c821f006a0ab408b889307f208d402b8173009e12ac81788b3215a10a435c806702fa35ec73c400b836a0ab41fc821f0ca208d402b812702e6063411c80e5096a12ac11d902f116610a421586b902b22ef43c340078036002a001c1b50006) (ReplayFast.packedGroup 1 0x36000400280111ae606d406480090006001c36881a1024e06343d98235004208e4328821f15b62a5401a800b0cfe1de40f986a3001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35212 : (runProg 6 (evenMask 217) (s35212,get4 s35212 0) p35212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [12] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h32 h39 h44 h56 h64 h79 h80 h96 h103 h108 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s35212 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4651,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5593,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6936 u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z162 u12 12),Z3716,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u24 Z1007 24),Z4869,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1867,Z5996,Z1867,Z1867⟩,⟨(R u56 Z2647 56),(R (R Z7306 u64 64) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z298,Z3999,Z298,Z298⟩,⟨(R Z1199 u88 88),Z5090,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2045,Z6412,Z2045,Z2045⟩,⟨(R (R u56 Z2861 56) u64 64),Z7526,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z501,Z4384,Z501,Z501⟩,⟨Z1406,Z5380,Z1406,Z1406⟩,⟨(R u45 Z2299 45),(R Z6688 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7741 u44 44) u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z923,(R Z4738 u12 12),Z923,Z923⟩,⟨Z1751,Z5646,Z1751,Z1751⟩,⟨(R u113 Z2517 113),Z7011,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z184,Z3762,Z184,Z184⟩,⟨Z1039,(R Z4937 u12 12),Z1039,Z1039⟩,⟨Z1943,Z6096,Z1943,Z1943⟩,⟨Z2731,(R Z7412 u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u24 Z356 24),(R Z4050 u12 12),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1286 93),Z5132,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),Z6520,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2970 u60 60),(R Z7563 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z541,Z4479,Z541,Z541⟩,⟨Z1447,Z5442,Z1447,Z1447⟩,⟨Z2329,(R Z6784 u80 80),Z2329,Z2329⟩,⟨(R Z3182 u64 64),(R (R Z7769 u44 44) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3582,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z960,Z4798,Z960,Z960⟩,⟨Z1789,(R (R Z5711 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u113 Z2549 113),Z7099,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨(R u24 Z1111 24),(R (R (R Z4980 u12 12) u32 32) u96 96),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1971,Z6204,Z1971,Z1971⟩,⟨(R Z2782 u120 120),(R (R (R Z7454 u44 44) u80 80) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4147 u32 32) u96 96),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1330,Z5182,Z1330,Z1330⟩,⟨Z2171,Z6580,Z2171,Z2171⟩,⟨Z2997,(R (R Z7613 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z599,(R (R Z4528 u32 32) u96 96),Z599,Z599⟩,⟨(R u93 Z1489 93),Z5492,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2361 109),Z6813,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3254,(R (R Z7800 u44 44) u108 108),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3656,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z991,Z4831,Z991,Z991⟩,⟨Z1831,(R (R Z5745 u32 32) u96 96),Z1831,Z1831⟩,⟨(R u49 Z2588 49),(R (R Z7201 u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z282,Z3876,Z282,Z282⟩,⟨(R u24 Z1149 24),(R Z5023 u12 12),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u39 Z2002 39),(R (R (R Z6323 u44 44) u80 80) u108 108),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z465,Z4314,Z465,Z465⟩,⟨Z1356,Z5343,Z1356,Z1356⟩,⟨(R Z2212 u44 44),(R (R Z6632 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3032 124),Z7699,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z714,Z4564,Z714,Z714⟩,⟨(R u93 Z1533 93),(R (R Z5537 u32 32) u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2420 109),(R (R Z6865 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3328,(R (R Z7824 u44 44) u108 108),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3422,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4671,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5602 u32 32) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6945 u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3722,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1018,Z4887,Z1018,Z1018⟩,⟨Z1871,Z6012,Z1871,Z1871⟩,⟨Z2664,(R Z7369 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u39 Z310 39),Z4012,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5096,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u56 Z2050 56),Z6428,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u113 Z2928 113),Z7534,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z505,(R (R Z4425 u32 32) u96 96),Z505,Z505⟩,⟨Z1410,Z5389,Z1410,Z1410⟩,⟨(R u45 Z2312 45),(R Z6716 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7748 u44 44) u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z35,Z35⟩,⟨Z928,(R Z4744 u12 12),Z928,Z928⟩,⟨Z1756,(R (R Z5656 u32 32) u96 96),Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R (R Z7016 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z188,Z3767,Z188,Z188⟩,⟨(R u29 Z1044 29),(R Z4943 u12 12),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1949,Z6128,Z1949,Z1949⟩,⟨(R u56 Z2748 56),(R (R Z7422 u64 64) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z364,(R Z4070 u12 12),Z364,Z364⟩,⟨(R u93 Z1299 93),(R (R Z5139 u32 32) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),Z6540,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,Z7582,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z545 79),Z4495,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u124 Z1454 124),Z5448,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2333 45),(R (R Z6792 u64 64) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3205,(R (R Z7778 u44 44) u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,Z4804,Z971,Z971⟩,⟨(R Z1813 u103 103),(R (R Z5718 u32 32) u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2553 113),(R (R Z7138 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z261,Z3850,Z261,Z261⟩,⟨Z1131,(R (R (R Z4991 u12 12) u32 32) u96 96),Z1131,Z1131⟩,⟨Z1975,Z6228,Z1975,Z1975⟩,⟨Z2787,(R (R (R Z7461 u44 44) u80 80) u108 108),Z2787,Z2787⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4156,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1342,Z5315,Z1342,Z1342⟩,⟨(R Z2183 u108 108),Z6596,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3015,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3015,Z3015⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4534 u32 32) u96 96),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1495 93),Z5501,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2365 109),Z6833,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3261,(R Z7807 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z995 24),Z4840,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1845,Z5801,Z1845,Z1845⟩,⟨(R u113 Z2602 113),Z7224,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z286,Z3880,Z286,Z286⟩,⟨(R u24 Z1155 24),(R Z5042 u12 12),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u39 Z2032 39),(R Z6336 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7487 u64 64) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4327 u32 32) u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1360,Z5357,Z1360,Z1360⟩,⟨Z2231,(R (R Z6639 u44 44) u108 108),Z2231,Z2231⟩,⟨Z3038,(R (R Z7712 u44 44) u108 108),Z3038,Z3038⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4588,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R Z1552 u96 96),Z5550,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6869,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3337,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,Z4704,Z894,Z894⟩,⟨Z1712,Z5618,Z1712,Z1712⟩,⟨(R u113 Z2509 113),(R Z6958 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z175,Z3738,Z175,Z175⟩,⟨Z1025,(R Z4905 u12 12),Z1025,Z1025⟩,⟨(R u109 Z1905 109),Z6048,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2677 u120 120),(R (R Z7378 u44 44) u108 108),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u79 Z331 79),Z4024,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1213 24),Z5105,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2074,Z6444,Z2074,Z2074⟩,⟨Z2942,(R (R Z7548 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z509,Z4435,Z509,Z509⟩,⟨Z1415,(R (R Z5420 u32 32) u96 96),Z1415,Z1415⟩,⟨(R u109 Z2316 109),(R Z6733 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7752 u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,Z4761,Z932,Z932⟩,⟨Z1761,(R (R Z5662 u32 32) u96 96),Z1761,Z1761⟩,⟨(R u49 Z2525 49),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z192,Z3793,Z192,Z192⟩,⟨(R u93 Z1077 93),(R Z4957 u12 12),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1956,Z6156,Z1956,Z1956⟩,⟨Z2768,(R (R Z7443 u64 64) u80 80),Z2768,Z2768⟩⟩,⟨⟨(R u24 Z370 24),(R Z4087 u12 12),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1317,(R (R Z5146 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2136,Z6552,Z2136,Z2136⟩,⟨(R u124 Z2985 124),(R Z7596 u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4515 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1468 29),(R (R Z5457 u32 32) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2337 45),Z6800,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3209,Z7784,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z982,Z4814,Z982,Z982⟩,⟨Z1818,(R (R Z5724 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R (R Z7153 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z268,Z3856,Z268,Z268⟩,⟨Z1141,(R (R (R Z5002 u12 12) u32 32) u96 96),Z1141,Z1141⟩,⟨(R u39 Z1983 39),Z6272,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7465 u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4262,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,Z5321,Z1347,Z1347⟩,⟨Z2187,Z6608,Z2187,Z2187⟩,⟨(R Z3020 u60 60),(R Z7626 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4546 u32 32) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z5522,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6847 u64 64),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R u124 Z3296 124),(R Z7816 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3682,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z999,(R (R Z4850 u32 32) u96 96),Z999,Z999⟩,⟨Z1851,Z5852,Z1851,Z1851⟩,⟨(R u113 Z2612 113),(R Z7271 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z290,Z3884,Z290,Z290⟩,⟨Z1186,Z5073,Z1186,Z1186⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6360,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7495,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z491,Z4344,Z491,Z491⟩,⟨Z1380,(R (R Z5366 u32 32) u96 96),Z1380,Z1380⟩,⟨Z2235,(R (R (R Z6651 u44 44) u64 64) u108 108),Z2235,Z2235⟩,⟨(R u124 Z3082 124),(R Z7722 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u79 Z768 79),Z4600,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u29 Z1568 29),Z5570,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z6882 u64 64),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3352,(R Z7845 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3470,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R Z4733 u12 12),Z908,Z908⟩,⟨Z1735,Z5633,Z1735,Z1735⟩,⟨(R u113 Z2513 113),(R (R Z6994 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z179,Z3758,Z179,Z179⟩,⟨Z1035,(R Z4914 u12 12),Z1035,Z1035⟩,⟨Z1931,(R (R Z6076 u44 44) u108 108),Z1931,Z1931⟩,⟨(R u113 Z2713 113),(R Z7400 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4032,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u24 Z1222 24) u32 32),(R (R Z5116 u32 32) u96 96),(R (R u24 Z1222 24) u32 32),(R (R u24 Z1222 24) u32 32)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6504,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2964,Z7552,Z2964,Z2964⟩⟩,⟨⟨Z532,(R (R Z4470 u32 32) u96 96),Z532,Z532⟩,⟨(R (R (R Z1439 u12 12) u32 32) u60 60),Z5430,(R (R (R Z1439 u12 12) u32 32) u60 60),(R (R (R Z1439 u12 12) u32 32) u60 60)⟩,⟨(R u109 Z2322 109),(R Z6779 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7760,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z941,(R (R Z4788 u32 32) u96 96),Z941,Z941⟩,⟨(R u39 Z1770 39),Z5691,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2529 49),(R Z7035 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1095,(R Z4964 u12 12),Z1095,Z1095⟩,⟨Z1964,Z6184,Z1964,Z1964⟩,⟨Z2778,(R Z7447 u80 80),Z2778,Z2778⟩⟩,⟨⟨Z383,(R Z4115 u12 12),Z383,Z383⟩,⟨Z1323,Z5163,Z1323,Z1323⟩,⟨(R Z2157 u44 44),(R Z6568 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2989,Z7606,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4520 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1484 93),(R (R Z5463 u32 32) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),Z6808,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3235 u64 64),(R Z7795 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z986,Z4819,Z986,Z986⟩,⟨Z1824,(R (R Z5737 u32 32) u96 96),Z1824,Z1824⟩,⟨(R u49 Z2576 49),(R Z7169 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z275,Z3868,Z275,Z275⟩,⟨(R Z1145 u88 88),(R (R (R Z5007 u12 12) u32 32) u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1998 39),(R Z6300 u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u39 Z2804 39),(R (R (R Z7469 u44 44) u80 80) u108 108),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u65 Z447 65),Z4277,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1352,Z5330,Z1352,Z1352⟩,⟨Z2204,Z6620,Z2204,Z2204⟩,⟨(R u124 Z3028 124),(R (R Z7690 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z693,(R (R Z4550 u32 32) u96 96),Z693,Z693⟩,⟨(R u29 Z1509 29),(R (R Z5532 u32 32) u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6857,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3323,(R (R Z7820 u44 44) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3708,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1003,(R (R Z4857 u32 32) u96 96),Z1003,Z1003⟩,⟨Z1860,Z5976,Z1860,Z1860⟩,⟨(R u113 Z2616 113),Z7287,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z294,Z3970,Z294,Z294⟩,⟨(R Z1195 u88 88),Z5078,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6392,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u56 Z2852 56),(R (R Z7515 u44 44) u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z497,Z4367,Z497,Z497⟩,⟨Z1394,(R (R Z5372 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2239 u108 108),Z6664,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3089 124),(R (R Z7734 u44 44) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4615,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5580,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6908,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4655,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5598 u32 32) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),(R Z6938 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z164,Z3718,Z164,Z164⟩,⟨(R u24 Z1008 24),Z4871,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1868 u108 108),Z6000,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2652 u60 60),(R (R Z7355 u44 44) u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z299,(R (R Z4006 u32 32) u96 96),Z299,Z299⟩,⟨Z1200,(R (R Z5091 u32 32) u96 96),Z1200,Z1200⟩,⟨(R u56 Z2046 56),Z6416,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u49 Z2895 49),(R Z7530 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z502,Z4403,Z502,Z502⟩,⟨Z1407,Z5381,Z1407,Z1407⟩,⟨(R u45 Z2301 45),Z6692,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3100 124),Z7743,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,(R (R (R Z4740 u12 12) u32 32) u96 96),Z924,Z924⟩,⟨Z1752,Z5652,Z1752,Z1752⟩,⟨(R u113 Z2518 113),Z7012,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z185,Z3763,Z185,Z185⟩,⟨(R Z1040 u88 88),(R Z4938 u12 12),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1945,(R Z6100 u64 64),Z1945,Z1945⟩,⟨Z2734,(R Z7415 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u24 Z359 24),(R Z4052 u12 12),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1287 93),Z5136,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z6524,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2973 124),Z7578,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z542,Z4487,Z542,Z542⟩,⟨(R u124 Z1448 124),(R (R Z5443 u32 32) u96 96),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2330 45),(R Z6785 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3183,(R Z7775 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3585,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z967,Z4800,Z967,Z967⟩,⟨Z1799,(R (R Z5712 u32 32) u96 96),Z1799,Z1799⟩,⟨(R u113 Z2550 113),(R (R Z7100 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z249,Z3843,Z249,Z249⟩,⟨Z1114,(R Z4982 u12 12),Z1114,Z1114⟩,⟨Z1972,(R (R Z6208 u44 44) u108 108),Z1972,Z1972⟩,⟨(R Z2783 u120 120),(R Z7455 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4148 u32 32) u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1335,Z5192,Z1335,Z1335⟩,⟨Z2179,Z6584,Z2179,Z2179⟩,⟨Z2999,(R (R Z7614 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z605,(R (R Z4529 u32 32) u96 96),Z605,Z605⟩,⟨(R u93 Z1490 93),Z5493,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),(R Z6817 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3258,(R (R Z7801 u44 44) u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3671,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z992,Z4833,Z992,Z992⟩,⟨Z1834,(R (R Z5746 u32 32) u96 96),Z1834,Z1834⟩,⟨(R u49 Z2589 49),(R (R Z7208 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z283,Z3877,Z283,Z283⟩,⟨(R u24 Z1151 24),(R Z5024 u12 12),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u39 Z2003 39),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2835 u120 120),(R (R Z7478 u64 64) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z466,Z4315,Z466,Z466⟩,⟨Z1357,Z5350,Z1357,Z1357⟩,⟨Z2215,(R (R Z6633 u44 44) u108 108),Z2215,Z2215⟩,⟨(R u124 Z3033 124),Z7700,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z715,Z4568,Z715,Z715⟩,⟨(R u93 Z1534 93),(R (R Z5540 u32 32) u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z6866 u44 44) u108 108),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3331,(R (R Z7825 u44 44) u108 108),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3427,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4687,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5603 u32 32) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),Z6950,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z172,Z3733,Z172,Z172⟩,⟨Z1019,Z4888,Z1019,Z1019⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6016,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u124 Z2668 124),(R (R Z7370 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z321 u15 15),Z4015,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u24 Z1207 24),Z5101,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2067,Z6432,Z2067,Z2067⟩,⟨(R u113 Z2933 113),(R (R Z7539 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z506,(R (R Z4426 u32 32) u96 96),Z506,Z506⟩,⟨Z1411,Z5398,Z1411,Z1411⟩,⟨(R u109 Z2313 109),Z6723,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7749 u44 44) u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z929,(R Z4750 u12 12),Z929,Z929⟩,⟨Z1757,(R (R Z5657 u32 32) u96 96),Z1757,Z1757⟩,⟨Z2522,(R (R Z7017 u44 44) u108 108),Z2522,Z2522⟩⟩,⟨⟨Z189,Z3769,Z189,Z189⟩,⟨Z1065,(R Z4950 u12 12),Z1065,Z1065⟩,⟨Z1951,Z6132,Z1951,Z1951⟩,⟨(R u56 Z2749 56),(R Z7436 u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u24 Z365 24),(R (R (R Z4078 u12 12) u32 32) u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1304,(R (R Z5141 u32 32) u96 96),Z1304,Z1304⟩,⟨(R u109 Z2122 109),(R (R Z6541 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2982,(R Z7587 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z546,Z4507,Z546,Z546⟩,⟨(R u124 Z1455 124),Z5453,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2334 45),Z6793,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3206,(R (R Z7779 u44 44) u108 108),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z979,Z4806,Z979,Z979⟩,⟨(R Z1814 u103 103),(R (R Z5719 u32 32) u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2554 113),Z7148,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z262,Z3852,Z262,Z262⟩,⟨Z1138,(R Z4993 u12 12),Z1138,Z1138⟩,⟨Z1976,Z6256,Z1976,Z1976⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7462 u80 80),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z406,Z4167,Z406,Z406⟩,⟨Z1343,(R (R Z5316 u32 32) u96 96),Z1343,Z1343⟩,⟨(R Z2184 u108 108),(R Z6599 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3016,Z7618,Z3016,Z3016⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4535 u32 32) u96 96),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1497 93),Z5508,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2381,(R Z6838 u64 64),Z2381,Z2381⟩,⟨Z3263,Z7808,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z996 24),Z4842,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1847,Z5806,Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R (R Z7250 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z287,Z3881,Z287,Z287⟩,⟨(R u24 Z1158 24),(R Z5046 u12 12),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6344 u80 80),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R Z2839 u103 103),(R (R Z7488 u64 64) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z486,(R (R Z4328 u32 32) u96 96),Z486,Z486⟩,⟨Z1368,Z5358,Z1368,Z1368⟩,⟨Z2232,(R (R Z6640 u44 44) u108 108),Z2232,Z2232⟩,⟨Z3051,(R (R Z7713 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4595,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1553,Z5552,Z1553,Z1553⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z6873 u64 64),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3339,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,Z4707,Z905,Z905⟩,⟨Z1723,Z5620,Z1723,Z1723⟩,⟨(R u113 Z2510 113),(R (R Z6964 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z176,Z3739,Z176,Z176⟩,⟨Z1029,(R Z4906 u12 12),Z1029,Z1029⟩,⟨(R u109 Z1906 109),Z6052,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),(R (R Z7379 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z332,Z4027,Z332,Z332⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5106,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6448 u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2946,(R (R Z7549 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z510,Z4444,Z510,Z510⟩,⟨(R (R (R Z1436 u12 12) u32 32) u60 60),Z5421,(R (R (R Z1436 u12 12) u32 32) u60 60),(R (R (R Z1436 u12 12) u32 32) u60 60)⟩,⟨(R u109 Z2318 109),(R Z6747 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z933,Z4784,Z933,Z933⟩,⟨Z1762,Z5671,Z1762,Z1762⟩,⟨(R u49 Z2526 49),(R Z7026 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z193,Z3794,Z193,Z193⟩,⟨(R u93 Z1082 93),(R Z4959 u12 12),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1961,Z6164,Z1961,Z1961⟩,⟨Z2769,(R Z7444 u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u24 Z372 24),(R Z4088 u12 12),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1319,(R (R Z5147 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2145,Z6556,Z2145,Z2145⟩,⟨(R u124 Z2986 124),(R (R Z7598 u44 44) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4516 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1472 29),(R (R Z5458 u32 32) u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2338 45),Z6801,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3211,(R Z7786 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z87,Z3633,Z87,Z87⟩,⟨Z983,(R (R Z4815 u32 32) u96 96),Z983,Z983⟩,⟨Z1819,(R (R Z5732 u32 32) u96 96),Z1819,Z1819⟩,⟨(R u113 Z2558 113),(R (R Z7154 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z270,Z3857,Z270,Z270⟩,⟨(R Z1142 u88 88),(R (R (R Z5003 u12 12) u32 32) u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1984 39),Z6280,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2796 56),(R Z7466 u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4270 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,Z5325,Z1348,Z1348⟩,⟨(R Z2188 u108 108),Z6612,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3021 u60 60),(R Z7629 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4547 u32 32) u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1506 29),Z5523,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),(R (R Z6849 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3302 124),(R Z7817 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1000 24),(R (R Z4852 u32 32) u96 96),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1854,(R (R Z5926 u44 44) u108 108),Z1854,Z1854⟩,⟨(R u113 Z2613 113),(R (R Z7272 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z291,Z3885,Z291,Z291⟩,⟨Z1187,Z5075,Z1187,Z1187⟩,⟨(R u39 Z2037 39),Z6368,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u56 Z2846 56),Z7496,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z492,Z4350,Z492,Z492⟩,⟨Z1382,(R (R Z5367 u32 32) u96 96),Z1382,Z1382⟩,⟨(R Z2236 u108 108),(R (R (R Z6652 u44 44) u64 64) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3083 124),(R Z7726 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4602,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1590 93),Z5571,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2469,(R Z6886 u80 80),Z2469,Z2469⟩,⟨Z3355,(R Z7847 u64 64),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z920,(R Z4735 u12 12),Z920,Z920⟩,⟨Z1736,Z5636,Z1736,Z1736⟩,⟨(R u113 Z2514 113),(R (R Z7002 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z180,Z3759,Z180,Z180⟩,⟨(R Z1036 u88 88),(R Z4915 u12 12),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1936,Z6080,Z1936,Z1936⟩,⟨(R u113 Z2714 113),(R (R (R Z7404 u44 44) u80 80) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4043,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1254,(R (R Z5127 u32 32) u96 96),Z1254,Z1254⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z6508 u44 44) u108 108),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2965,Z7553,Z2965,Z2965⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R (R Z4471 u32 32) u96 96),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨Z1441,(R (R Z5432 u32 32) u96 96),Z1441,Z1441⟩,⟨(R u109 Z2323 109),(R Z6780 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3158,(R Z7762 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3570,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z957,Z4789,Z957,Z957⟩,⟨(R u39 Z1782 39),Z5693,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2530 49),(R Z7074 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1098 24),(R (R (R Z4968 u12 12) u32 32) u96 96),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1966,Z6192,Z1966,Z1966⟩,⟨Z2779,(R Z7448 u80 80),Z2779,Z2779⟩⟩,⟨⟨Z386,(R Z4116 u12 12),Z386,Z386⟩,⟨Z1327,Z5164,Z1327,Z1327⟩,⟨(R Z2158 u44 44),Z6572,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2990,Z7608,Z2990,Z2990⟩⟩,⟨⟨Z562,(R (R Z4525 u32 32) u96 96),Z562,Z562⟩,⟨(R u93 Z1485 93),Z5475,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),Z6810,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3237,(R (R Z7797 u44 44) u108 108),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z988,Z4825,Z988,Z988⟩,⟨Z1825,(R (R Z5738 u32 32) u96 96),Z1825,Z1825⟩,⟨(R u49 Z2577 49),(R Z7171 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z276,Z3873,Z276,Z276⟩,⟨Z1146,(R (R (R Z5010 u12 12) u32 32) u96 96),Z1146,Z1146⟩,⟨(R u39 Z1999 39),(R Z6312 u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u39 Z2807 39),(R (R (R Z7470 u44 44) u80 80) u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z452 65),Z4280,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1353,Z5340,Z1353,Z1353⟩,⟨Z2209,Z6624,Z2209,Z2209⟩,⟨(R u124 Z3029 124),(R Z7696 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z694,(R (R Z4551 u32 32) u96 96),Z694,Z694⟩,⟨(R u29 Z1510 29),(R (R Z5533 u32 32) u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2409 109),(R Z6862 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3325,(R (R Z7821 u44 44) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3710,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1004,(R (R Z4858 u32 32) u96 96),Z1004,Z1004⟩,⟨Z1863,Z5980,Z1863,Z1863⟩,⟨(R u113 Z2617 113),Z7290,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z295,Z3988,Z295,Z295⟩,⟨(R Z1196 u88 88),Z5079,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2041,Z6396,Z2041,Z2041⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7516,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z498,(R (R Z4378 u32 32) u96 96),Z498,Z498⟩,⟨Z1395,Z5373,Z1395,Z1395⟩,⟨(R Z2240 u108 108),Z6668,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3091 124),Z7735,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4616,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1594 93),Z5586,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6914,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3401,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4656,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5599 u32 32) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2494 49),(R (R (R Z6939 u44 44) u80 80) u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3719,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1009,Z4874,Z1009,Z1009⟩,⟨(R Z1869 u108 108),(R (R Z6004 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u124 Z2662 124),Z7357,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z300,(R (R Z4007 u32 32) u96 96),Z300,Z300⟩,⟨(R u24 Z1202 24),Z5093,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u56 Z2047 56),Z6420,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2921 113),(R (R Z7532 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z503,Z4415,Z503,Z503⟩,⟨Z1408,Z5383,Z1408,Z1408⟩,⟨(R u45 Z2303 45),Z6696,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7744,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,(R Z4741 u12 12),Z926,Z926⟩,⟨Z1753,(R (R Z5653 u32 32) u96 96),Z1753,Z1753⟩,⟨(R u113 Z2519 113),Z7014,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z186,Z3764,Z186,Z186⟩,⟨(R Z1041 u88 88),(R (R (R Z4941 u12 12) u32 32) u96 96),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1946,Z6108,Z1946,Z1946⟩,⟨(R u56 Z2736 56),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u24 Z361 24),(R Z4063 u12 12),(R u24 Z361 24),(R u24 Z361 24)⟩,⟨(R u93 Z1292 93),Z5137,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),Z6528,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2975 124),Z7579,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u79 Z543 79),Z4488,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u124 Z1449 124),Z5445,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2331 45),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3195,(R (R Z7776 u44 44) u108 108),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3587,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z968,Z4801,Z968,Z968⟩,⟨Z1800,(R (R Z5715 u32 32) u96 96),Z1800,Z1800⟩,⟨(R u113 Z2551 113),(R (R Z7130 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z256,Z3847,Z256,Z256⟩,⟨Z1120,(R Z4984 u12 12),Z1120,Z1120⟩,⟨Z1973,Z6220,Z1973,Z1973⟩,⟨(R Z2784 u120 120),(R Z7457 u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4152,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1336,Z5313,Z1336,Z1336⟩,⟨Z2180,Z6588,Z2180,Z2180⟩,⟨Z3011,(R (R Z7615 u44 44) u108 108),Z3011,Z3011⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4531 u32 32) u96 96),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1492 93),Z5497,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),Z6829,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3259,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3672,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z993,Z4836,Z993,Z993⟩,⟨Z1837,(R (R Z5752 u32 32) u96 96),Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z7210,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z284,Z3878,Z284,Z284⟩,⟨(R u24 Z1153 24),(R Z5027 u12 12),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2030,(R Z6328 u80 80),Z2030,Z2030⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7482 u64 64) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z476,Z4319,Z476,Z476⟩,⟨Z1358,(R (R Z5352 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2229,(R (R Z6636 u44 44) u108 108),Z2229,Z2229⟩,⟨(R u124 Z3034 124),(R (R Z7705 u44 44) u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4572,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z5541 u32 32) u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R Z6867 u44 44) u108 108),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3333,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4702,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5606 u32 32) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z6952 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z173,Z3735,Z173,Z173⟩,⟨Z1023,Z4896,Z1023,Z1023⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6024,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u124 Z2669 124),(R Z7376 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u79 Z328 79),Z4016,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5103,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2069,Z6436,Z2069,Z2069⟩,⟨(R u113 Z2934 113),(R (R Z7546 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z507,(R (R Z4427 u32 32) u96 96),Z507,Z507⟩,⟨Z1412,Z5401,Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R (R Z6724 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,(R (R Z7750 u44 44) u108 108),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z930,Z4755,Z930,Z930⟩,⟨Z1759,(R (R Z5658 u32 32) u96 96),Z1759,Z1759⟩,⟨(R u49 Z2523 49),(R (R Z7018 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z190,Z3773,Z190,Z190⟩,⟨(R u93 Z1070 93),(R Z4951 u12 12),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1953,Z6136,Z1953,Z1953⟩,⟨(R u56 Z2750 56),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u24 Z367 24),(R (R (R Z4079 u12 12) u32 32) u96 96),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1307,(R (R Z5142 u32 32) u96 96),Z1307,Z1307⟩,⟨(R u109 Z2128 109),(R (R Z6544 u44 44) u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2983 124),(R (R Z7590 u44 44) u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z547,(R (R Z4513 u32 32) u96 96),Z547,Z547⟩,⟨(R u124 Z1459 124),(R (R Z5454 u32 32) u96 96),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2335 45),Z6795,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3207,(R (R Z7780 u44 44) u108 108),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z980,Z4811,Z980,Z980⟩,⟨Z1815,(R (R Z5720 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u113 Z2555 113),(R Z7151 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z263,Z3854,Z263,Z263⟩,⟨Z1139,(R Z4996 u12 12),Z1139,Z1139⟩,⟨(R u39 Z1978 39),Z6260,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u56 Z2792 56),(R Z7463 u80 80),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4184,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1344,Z5317,Z1344,Z1344⟩,⟨(R Z2185 u108 108),(R Z6600 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3018,Z7619,Z3018,Z3018⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4536 u32 32) u96 96),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5510 u32 32) u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2382,(R (R Z6841 u44 44) u108 108),Z2382,Z2382⟩,⟨(R u124 Z3291 124),(R Z7811 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3679,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z997,Z4847,Z997,Z997⟩,⟨Z1848,Z5809,Z1848,Z1848⟩,⟨(R u113 Z2604 113),(R (R Z7258 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z288,Z3882,Z288,Z288⟩,⟨Z1164,(R Z5049 u12 12),Z1164,Z1164⟩,⟨(R u39 Z2034 39),(R (R Z6348 u64 64) u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u56 Z2841 56),Z7490,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z488,Z4336,Z488,Z488⟩,⟨Z1369,(R (R Z5363 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2233,(R (R Z6644 u44 44) u108 108),Z2233,Z2233⟩,⟨(R u124 Z3079 124),(R (R Z7714 u44 44) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z722 u77 77),Z4596,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1564 29),Z5553,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2459 u64 64),(R Z6877 u64 64),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3341,(R (R (R Z7832 u44 44) u64 64) u108 108),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z906,Z4731,Z906,Z906⟩,⟨Z1729,Z5624,Z1729,Z1729⟩,⟨(R u113 Z2511 113),(R Z6970 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z177,Z3741,Z177,Z177⟩,⟨Z1030,(R (R (R Z4910 u12 12) u32 32) u96 96),Z1030,Z1030⟩,⟨(R Z1920 u103 103),Z6064,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2687 49),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4028,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5108,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R Z2078 u103 103),Z6496,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2952,(R (R Z7550 u44 44) u108 108),Z2952,Z2952⟩⟩,⟨⟨Z511,Z4451,Z511,Z511⟩,⟨(R (R Z1437 u12 12) u60 60),Z5422,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2319 109),(R (R Z6757 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7754,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z934,Z4786,Z934,Z934⟩,⟨Z1763,Z5674,Z1763,Z1763⟩,⟨(R u49 Z2527 49),(R Z7030 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3797,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),(R Z4960 u12 12),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1962,(R Z6168 u64 64),Z1962,Z1962⟩,⟨Z2770,(R Z7445 u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u24 Z373 24),(R Z4095 u12 12),(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1321,Z5158,Z1321,Z1321⟩,⟨Z2146,Z6560,Z2146,Z2146⟩,⟨(R u124 Z2987 124),(R Z7604 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4518 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1475 29),(R (R Z5459 u32 32) u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2339 45),(R Z6805 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3232 u64 64),(R Z7790 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z984,Z4816,Z984,Z984⟩,⟨Z1821,(R (R Z5733 u32 32) u96 96),Z1821,Z1821⟩,⟨Z2574,(R (R (R Z7157 u44 44) u64 64) u108 108),Z2574,Z2574⟩⟩,⟨⟨Z271,Z3861,Z271,Z271⟩,⟨(R Z1143 u88 88),(R (R (R Z5005 u12 12) u32 32) u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1989 39),Z6284,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7467 u64 64) u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4272 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,Z5326,Z1350,Z1350⟩,⟨Z2189,Z6613,Z2189,Z2189⟩,⟨(R Z3023 u60 60),(R Z7631 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z671,(R (R Z4548 u32 32) u96 96),Z671,Z671⟩,⟨(R u29 Z1507 29),Z5526,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6855 u64 64),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R (R Z3314 u96 96) u120 120),(R (R Z7818 u44 44) u108 108),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1001 24),(R (R Z4853 u32 32) u96 96),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1856,Z5938,Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R (R Z7273 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z292,Z3886,Z292,Z292⟩,⟨Z1190,Z5076,Z1190,Z1190⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z6376 u44 44) u108 108),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7497,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z495,Z4351,Z495,Z495⟩,⟨Z1383,(R (R Z5368 u32 32) u96 96),Z1383,Z1383⟩,⟨(R Z2237 u108 108),Z6656,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3085 124),(R Z7729 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4603,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5575,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2475,(R (R Z6894 u44 44) u108 108),Z2475,Z2475⟩,⟨Z3357,(R Z7850 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z921,(R Z4736 u12 12),Z921,Z921⟩,⟨Z1749,Z5637,Z1749,Z1749⟩,⟨(R u113 Z2515 113),(R Z7008 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z181,Z3760,Z181,Z181⟩,⟨(R Z1037 u88 88),(R Z4916 u12 12),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1937,Z6084,Z1937,Z1937⟩,⟨(R u113 Z2719 113),(R Z7405 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z353,Z4044,Z353,Z353⟩,⟨(R u29 Z1255 29),Z5128,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2082 u120 120),Z6512,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2966,(R Z7556 u64 64),Z2966,Z2966⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4472 u32 32) u96 96),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1442,Z5436,Z1442,Z1442⟩,⟨(R u109 Z2325 109),(R Z6782 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3179 u64 64),(R Z7765 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,Z4792,Z958,Z958⟩,⟨(R u39 Z1783 39),(R (R Z5708 u32 32) u96 96),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2531 49),(R (R Z7081 u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3827,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1107 24),(R Z4970 u12 12),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1967,Z6196,Z1967,Z1967⟩,⟨Z2780,(R (R Z7452 u64 64) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z392,Z4126,Z392,Z392⟩,⟨Z1328,Z5176,Z1328,Z1328⟩,⟨(R Z2159 u44 44),(R (R Z6573 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2991,(R Z7611 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z593,(R (R Z4526 u32 32) u96 96),Z593,Z593⟩,⟨(R u93 Z1486 93),Z5476,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),(R (R Z6811 u44 44) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3242,(R (R Z7798 u44 44) u108 108),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3645,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z989,(R (R Z4827 u32 32) u96 96),Z989,Z989⟩,⟨Z1828,(R (R Z5741 u32 32) u96 96),Z1828,Z1828⟩,⟨(R u49 Z2578 49),(R Z7194 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z277,Z3874,Z277,Z277⟩,⟨(R Z1147 u88 88),(R (R (R Z5011 u12 12) u32 32) u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z2000 39),(R Z6316 u80 80),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2828,(R (R (R Z7471 u44 44) u80 80) u108 108),Z2828,Z2828⟩⟩,⟨⟨(R Z455 u77 77),Z4288,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1354,(R (R Z5341 u32 32) u96 96),Z1354,Z1354⟩,⟨(R Z2210 u44 44),(R Z6625 u64 64),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3030 124),Z7697,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z695,(R (R Z4552 u32 32) u96 96),Z695,Z695⟩,⟨(R u93 Z1531 93),(R (R Z5535 u32 32) u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),(R (R Z6863 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3326,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,⟨Z1005,Z4859,Z1005,Z1005⟩,⟨(R Z1865 u108 108),Z5988,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2626,(R Z7299 u80 80),Z2626,Z2626⟩⟩,⟨⟨Z296,Z3991,Z296,Z296⟩,⟨(R Z1197 u88 88),Z5086,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u56 Z2042 56),(R Z6400 u64 64),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z7521 u64 64),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z499,(R (R Z4379 u32 32) u96 96),Z499,Z499⟩,⟨Z1400,Z5375,Z1400,Z1400⟩,⟨Z2241,Z6676,Z2241,Z2241⟩,⟨(R u124 Z3093 124),Z7738,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z792,Z4619,Z792,Z792⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z5587 u32 32) u96 96),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R Z2485 u80 80),(R (R Z6925 u44 44) u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3417,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4667,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5601 u32 32) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2496 49),(R Z6941 u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3721,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1017,Z4875,Z1017,Z1017⟩,⟨(R Z1870 u108 108),Z6008,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u124 Z2663 124),(R (R Z7363 u44 44) u108 108),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u39 Z307 39),(R (R Z4008 u32 32) u96 96),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u24 Z1204 24),Z5095,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u56 Z2049 56),(R (R Z6424 u44 44) u108 108),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u113 Z2927 113),Z7533,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z504,Z4420,Z504,Z504⟩,⟨Z1409,Z5388,Z1409,Z1409⟩,⟨(R u45 Z2306 45),(R Z6700 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7747 u64 64),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z927,(R Z4742 u12 12),Z927,Z927⟩,⟨Z1755,(R (R Z5654 u32 32) u96 96),Z1755,Z1755⟩,⟨(R u113 Z2520 113),(R Z7015 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z187,Z3765,Z187,Z187⟩,⟨Z1042,(R Z4942 u12 12),Z1042,Z1042⟩,⟨Z1948,Z6120,Z1948,Z1948⟩,⟨(R u56 Z2745 56),(R Z7417 u80 80),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4067 u12 12),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u93 Z1293 93),(R (R Z5138 u32 32) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),Z6536,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2976 124),(R (R Z7581 u44 44) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u79 Z544 79),Z4492,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1453,Z5447,Z1453,Z1453⟩,⟨(R u45 Z2332 45),(R Z6787 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3198,(R (R Z7777 u44 44) u108 108),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R (R Z4802 u32 32) u96 96),Z969,Z969⟩,⟨(R Z1812 u103 103),(R (R Z5716 u32 32) u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2552 113),(R Z7136 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z258,Z3848,Z258,Z258⟩,⟨Z1128,(R Z4985 u12 12),Z1128,Z1128⟩,⟨Z1974,Z6224,Z1974,Z1974⟩,⟨(R Z2786 u120 120),(R (R Z7460 u64 64) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4155,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1341,Z5314,Z1341,Z1341⟩,⟨Z2182,Z6592,Z2182,Z2182⟩,⟨Z3012,(R (R Z7616 u44 44) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4532 u32 32) u96 96),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),Z5498,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),(R (R Z6832 u44 44) u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3260,Z7804,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3674,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z994 24),(R (R Z4838 u32 32) u96 96),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1844 u44 44),Z5800,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2591 49),(R (R Z7220 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z285,Z3879,Z285,Z285⟩,⟨(R u24 Z1154 24),(R Z5028 u12 12),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u39 Z2031 39),(R Z6332 u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7485 u64 64) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z478,(R (R Z4326 u32 32) u96 96),Z478,Z478⟩,⟨Z1359,Z5353,Z1359,Z1359⟩,⟨Z2230,(R (R Z6637 u44 44) u108 108),Z2230,Z2230⟩,⟨(R u124 Z3035 124),Z7706,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4584,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1536 93),Z5542,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2435,(R (R (R Z6868 u44 44) u64 64) u108 108),Z2435,Z2435⟩,⟨Z3335,(R (R Z7828 u44 44) u108 108),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,Z4703,Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5607 u32 32) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),Z6954,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z174,Z3737,Z174,Z174⟩,⟨Z1024,Z4903,Z1024,Z1024⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6037,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u124 Z2674 124),(R (R Z7377 u44 44) u108 108),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z329,Z4023,Z329,Z329⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R Z5104 u32 32) u96 96),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2071,Z6440,Z2071,Z2071⟩,⟨(R u113 Z2939 113),(R (R Z7547 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z508,(R (R Z4428 u32 32) u96 96),Z508,Z508⟩,⟨Z1413,Z5419,Z1413,Z1413⟩,⟨(R u109 Z2315 109),(R Z6730 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7751 u44 44) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z931,(R (R Z4757 u32 32) u96 96),Z931,Z931⟩,⟨Z1760,(R (R Z5661 u32 32) u96 96),Z1760,Z1760⟩,⟨(R u49 Z2524 49),(R (R Z7020 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z191,Z3774,Z191,Z191⟩,⟨(R u93 Z1076 93),(R (R (R Z4955 u12 12) u32 32) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1954,(R (R Z6144 u44 44) u108 108),Z1954,Z1954⟩,⟨Z2754,(R Z7438 u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u24 Z369 24),(R (R (R Z4080 u12 12) u32 32) u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1315,(R (R Z5143 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2133,Z6548,Z2133,Z2133⟩,⟨(R u124 Z2984 124),Z7592,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z548,(R (R Z4514 u32 32) u96 96),Z548,Z548⟩,⟨(R Z1460 u96 96),(R (R Z5455 u32 32) u96 96),(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u45 Z2336 45),(R (R Z6799 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3208,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z981,Z4812,Z981,Z981⟩,⟨(R Z1817 u103 103),(R (R Z5723 u32 32) u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),(R (R Z7152 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z267,Z3855,Z267,Z267⟩,⟨Z1140,(R Z4997 u12 12),Z1140,Z1140⟩,⟨(R u39 Z1982 39),(R (R Z6268 u44 44) u108 108),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7464 u80 80),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z429,Z4260,Z429,Z429⟩,⟨Z1345,Z5318,Z1345,Z1345⟩,⟨(R Z2186 u108 108),(R (R Z6604 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3019,(R Z7622 u64 64),Z3019,Z3019⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4545 u32 32) u96 96),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1500,(R (R Z5521 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u45 Z2383 45),Z6843,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3293,(R Z7814 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z998,(R (R Z4849 u32 32) u96 96),Z998,Z998⟩,⟨Z1850,Z5816,Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z7266,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z289,Z3883,Z289,Z289⟩,⟨Z1167,(R Z5050 u12 12),Z1167,Z1167⟩,⟨(R u39 Z2035 39),Z6352,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u56 Z2843 56),(R (R Z7494 u44 44) u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z489,Z4343,Z489,Z489⟩,⟨Z1370,(R (R Z5364 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2234,(R (R Z6648 u44 44) u108 108),Z2234,Z2234⟩,⟨(R u124 Z3080 124),(R (R (R Z7717 u44 44) u64 64) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u79 Z767 79),Z4599,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u29 Z1566 29),Z5566,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z6880 u64 64),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3351,Z7833,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z4732,Z907,Z907⟩,⟨Z1730,Z5632,Z1730,Z1730⟩,⟨(R u113 Z2512 113),(R (R Z6985 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z178,Z3756,Z178,Z178⟩,⟨Z1031,(R Z4912 u12 12),Z1031,Z1031⟩,⟨Z1924,Z6068,Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R Z7398 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4031,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5109,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6500,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2953,(R (R (R Z7551 u44 44) u64 64) u108 108),Z2953,Z2953⟩⟩,⟨⟨Z512,Z4452,Z512,Z512⟩,⟨(R (R (R Z1438 u12 12) u32 32) u60 60),Z5425,(R (R (R Z1438 u12 12) u32 32) u60 60),(R (R (R Z1438 u12 12) u32 32) u60 60)⟩,⟨(R u109 Z2320 109),Z6761,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7758 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,Z4787,Z936,Z936⟩,⟨Z1765,Z5678,Z1765,Z1765⟩,⟨(R u49 Z2528 49),(R Z7033 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1091,(R Z4961 u12 12),Z1091,Z1091⟩,⟨Z1963,Z6180,Z1963,Z1963⟩,⟨Z2777,(R (R (R Z7446 u44 44) u80 80) u108 108),Z2777,Z2777⟩⟩,⟨⟨Z380,(R Z4104 u12 12),Z380,Z380⟩,⟨Z1322,Z5159,Z1322,Z1322⟩,⟨Z2156,Z6564,Z2156,Z2156⟩,⟨(R u124 Z2988 124),(R (R Z7605 u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4519 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1483 29),(R (R Z5462 u32 32) u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2356 109),Z6807,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3234 u64 64),(R Z7793 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z985,Z4817,Z985,Z985⟩,⟨Z1822,(R (R Z5736 u32 32) u96 96),Z1822,Z1822⟩,⟨Z2575,(R Z7162 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z273,Z3866,Z273,Z273⟩,⟨(R Z1144 u88 88),(R (R (R Z5006 u12 12) u32 32) u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1996 39),Z6288,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u39 Z2801 39),(R (R (R Z7468 u44 44) u80 80) u108 108),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u65 Z446 65),Z4276,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1351,(R (R Z5329 u32 32) u96 96),Z1351,Z1351⟩,⟨Z2203,Z6616,Z2203,Z2203⟩,⟨(R u124 Z3026 124),Z7688,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z682,(R (R Z4549 u32 32) u96 96),Z682,Z682⟩,⟨(R u29 Z1508 29),Z5531,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),(R (R Z6856 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3318,(R (R Z7819 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3707,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1002 24),(R (R Z4854 u32 32) u96 96),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1857,Z5956,Z1857,Z1857⟩,⟨(R u113 Z2615 113),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z293,Z3946,Z293,Z293⟩,⟨Z1193,(R (R Z5077 u32 32) u96 96),Z1193,Z1193⟩,⟨(R u39 Z2039 39),Z6384,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z7500 u64 64),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z496,Z4352,Z496,Z496⟩,⟨Z1386,(R (R Z5371 u32 32) u96 96),Z1386,Z1386⟩,⟨(R Z2238 u108 108),Z6660,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3087 124),(R Z7731 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4604,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u93 Z1592 93),Z5576,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2482 u108 108),(R Z6900 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3372,(R Z7851 u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3491,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z922,(R Z4737 u12 12),Z922,Z922⟩,⟨Z1750,Z5642,Z1750,Z1750⟩,⟨(R u113 Z2516 113),Z7010,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z182,Z3761,Z182,Z182⟩,⟨(R Z1038 u88 88),(R Z4920 u12 12),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1940,Z6088,Z1940,Z1940⟩,⟨(R u113 Z2720 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z354,Z4048,Z354,Z354⟩,⟨(R u93 Z1281 93),Z5129,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,Z6516,Z2083,Z2083⟩,⟨(R Z2968 u60 60),(R Z7560 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u79 Z539 79),Z4476,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u124 Z1443 124),Z5438,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6783 u80 80),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3181 u64 64),(R Z7767 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3581,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z959,Z4797,Z959,Z959⟩,⟨(R u39 Z1784 39),(R (R Z5710 u32 32) u96 96),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2532 49),(R (R Z7088 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3829,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u24 Z1108 24),(R Z4972 u12 12),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1969,Z6200,Z1969,Z1969⟩,⟨(R Z2781 u120 120),(R Z7453 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4146 u32 32) u96 96),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1329,Z5177,Z1329,Z1329⟩,⟨Z2170,(R (R Z6576 u44 44) u108 108),Z2170,Z2170⟩,⟨Z2992,(R (R Z7612 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z594,(R (R Z4527 u32 32) u96 96),Z594,Z594⟩,⟨(R u93 Z1488 93),Z5480,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2360 109),Z6812,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3245,(R (R Z7799 u44 44) u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z990 24),Z4829,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1830,(R (R Z5742 u32 32) u96 96),Z1830,Z1830⟩,⟨(R u49 Z2579 49),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z281,Z3875,Z281,Z281⟩,⟨Z1148,(R Z5022 u12 12),Z1148,Z1148⟩,⟨(R u39 Z2001 39),(R Z6320 u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2831,(R (R (R Z7472 u44 44) u80 80) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z459,Z4292,Z459,Z459⟩,⟨Z1355,Z5342,Z1355,Z1355⟩,⟨(R Z2211 u44 44),(R Z6628 u64 64),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3031 124),(R (R Z7698 u44 44) u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z696,Z4556,Z696,Z696⟩,⟨(R u93 Z1532 93),(R (R Z5536 u32 32) u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z6864 u44 44) u108 108),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3327,(R (R Z7823 u44 44) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z160,Z3715,Z160,Z160⟩,⟨(R u24 Z1006 24),Z4867,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1866 u108 108),Z5992,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2628,(R (R (R Z7300 u44 44) u80 80) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z297,Z3995,Z297,Z297⟩,⟨(R Z1198 u88 88),Z5089,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u56 Z2044 56),Z6408,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z7524 u44 44) u108 108),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z500,(R (R Z4380 u32 32) u96 96),Z500,Z500⟩,⟨Z1402,Z5376,Z1402,Z1402⟩,⟨(R u45 Z2297 45),Z6680,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3096 124),(R Z7740 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R (R Z798 u12 12) u15 15) u32 32),Z4620,(R (R (R Z798 u12 12) u15 15) u32 32),(R (R (R Z798 u12 12) u15 15) u32 32)⟩,⟨Z1659,Z5591,Z1659,Z1659⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6931 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3382⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35212 ok35212)
