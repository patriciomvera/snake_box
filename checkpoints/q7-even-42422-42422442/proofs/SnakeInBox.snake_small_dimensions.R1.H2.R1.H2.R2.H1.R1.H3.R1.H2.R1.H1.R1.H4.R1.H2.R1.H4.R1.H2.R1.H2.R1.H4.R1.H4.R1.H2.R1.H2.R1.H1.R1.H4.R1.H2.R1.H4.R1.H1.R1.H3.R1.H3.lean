import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s18239 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 98966515908636) (lf 90119) (lf 90119)) (node (lf 2617548809) (lf 1130534362313244752) (lf 2617548809) (lf 2617548809)) (lf 14027366537) (lf 3424537)) (node (node (lf 1155085) (lf 12080283700) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 738668406630514702) (lf 131403519221903) (lf 131403519221903)) (lf 2056413) (lf 3440993)) (node (node (lf 97316511015049) (lf 1130531059214909452) (lf 97316511015049) (lf 97316511015049)) (node (lf 93696104703966975552176150) (lf 1107982273275625504) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7047274567) (lf 819744752982736926)) (node (node (lf 18143888187405) (lf 1071946881670430756) (lf 18143888187405) (lf 18143888187405)) (lf 12953559221) (lf 7986913395) (lf 6420178585559972954128))) (node (node (node (lf 7158066364012550996100) (lf 783713203023888414) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832137) (lf 639585916024897544) (lf 7046832137) (lf 7046832137)) (lf 112713566560397) (lf 3506477)) (node (node (lf 112710479126669) (lf 139650862661696) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288702993) (lf 6124994653782087483412) (lf 3288702993) (lf 3288702993)) (lf 6241755165) (lf 3506559)) (node (node (lf 12013723795) (lf 936833944174329870) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 7674638258362913259556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1908967) (lf 94568939520044)) (node (node (lf 855771350710796430) (lf 1130504673351368752) (lf 855771350710796430) (lf 855771350710796430)) (lf 8523341855) (lf 2023657) (lf 112159850332176))) (node (node (node (lf 13221798021) (lf 1144001175227203614) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651596) (lf 8560027915313891016712) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 12322920488879407054918) (lf 3375425)) (node (node (lf 3154370575) (lf 738675560167014408) (lf 3154370575) (lf 3154370575)) (node (lf 105564995960976) (lf 828744798566613014) (lf 105564995960976) (lf 105564995960976)) (lf 843811) (lf 94568939094040)) (node (node (lf 47830433718291) (lf 1044920335634071572) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953526453) (lf 8781713118765142343716) (lf 12953526453) (lf 12953526453)) (lf 1040495) (lf 105559559266368)) (node (node (lf 53328528777241) (lf 1130512370469748792) (lf 53328528777241) (lf 53328528777241)) (lf 869299194305118384) (lf 1148555360443547838) (lf 864777994168942616))) (node (node (node (lf 11208417415) (lf 100067235512366) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 6051207673089068548108) (lf 1433647) (lf 1433647)) (lf 133055068520594) (lf 3359055)) (node (node (lf 44531361898509) (lf 1130533257969762312) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973740181) (lf 792723697592205344) (lf 101716973740181) (lf 101716973740181)) (lf 1990819) (lf 774708756574732316)) (node (node (lf 18143619768329) (lf 108862053597216) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564843) (lf 9076861034940148318264) (lf 1564843) (lf 1564843)) (lf 909417) (lf 17046683715)) (node (node (lf 810742502000967812) (lf 1071964473856475204) (lf 810742502000967812) (lf 810742502000967812)) (lf 15369609413) (lf 3178761) (lf 13690830872)))) (node (node (node (node (lf 1204357) (lf 105563585773596) (lf 1204357) (lf 1204357)) (node (lf 7046832167) (lf 1062977065811017832) (lf 7046832167) (lf 7046832167)) (lf 1908945) (lf 3440925)) (node (node (lf 42334217805837) (lf 139650057355316) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 936826793187606542) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 2056415) (lf 3285391)) (node (node (lf 114910844559497) (lf 698139315632504846) (lf 114910844559497) (lf 114910844559497)) (node (lf 135802102669491) (lf 1107986671322202144) (lf 135802102669491) (lf 135802102669491)) (lf 7986798663) (lf 878307491057238046)) (node (node (lf 85837127663781805736280076) (lf 882796796832153638) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12685058205) (lf 1675403390463279188) (lf 7527046280379342618640))) (node (node (node (lf 4630585349) (lf 98966650126366) (lf 4630585349) (lf 4630585349)) (node (lf 3154485291) (lf 6789077433839769534472) (lf 3154485291) (lf 3154485291)) (lf 130305886822541) (lf 3506479)) (node (node (lf 112711552966797) (lf 139651667968076) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477585) (lf 828743699054985236) (lf 4362477585) (lf 4362477585)) (lf 794719) (lf 878288798419763216)) (node (node (lf 29138736029715) (lf 1062934733740933134) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737953558581) (lf 8560118002699601379364) (lf 35737953558581) (lf 35737953558581)) (lf 16040943819) (lf 878301994975412276)) (node (node (lf 18144022470681) (lf 1130512369932877872) (lf 18144022470681) (lf 18144022470681)) (lf 17114341567) (lf 16443580601) (lf 9664462864))) (node (node (node (lf 2617319431) (lf 810742497369554988) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577771) (lf 7674593206973476683784) (lf 130304007577771) (lf 130304007577771)) (lf 6510223437) (lf 3195205)) (node (node (lf 96217938927759) (lf 1130500272620437512) (lf 96217938927759) (lf 96217938927759)) (node (lf 3557187603) (lf 7674584207470803320854) (lf 3557187603) (lf 3557187603)) (lf 1925349) (lf 107214597963800)) (node (node (lf 47832447049751) (lf 738675561106538518) (lf 47832447049751) (lf 47832447049751)) (node (lf 499755) (lf 8560118003799113007142) (lf 499755) (lf 499755)) (lf 140203773485231) (lf 13087801408)) (node (node (lf 35736342700049) (lf 1130531062167699512) (lf 35736342700049) (lf 35736342700049)) (lf 106115624272048) (lf 1040449) (lf 94564442800152))) (node (node (node (lf 1677795335) (lf 11677646894) (lf 1677795335) (lf 1677795335)) (node (lf 91276186993368266130636814) (lf 828739301008474124) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 65426780905495) (lf 3359063)) (node (node (lf 18143082815497) (lf 698136016963354636) (lf 18143082815497) (lf 18143082815497)) (node (lf 101716973625493) (lf 1062939679260966944) (lf 101716973625493) (lf 101716973625493)) (lf 7047258181) (lf 864780749122306076)) (node (node (lf 31338296188937) (lf 129752774836256) (lf 31338296188937) (lf 31338296188937)) (node (lf 1466523) (lf 8781713142954398154832) (lf 1466523) (lf 1466523)) (lf 909361) (lf 783705503086870544)) (node (node (lf 8412526040113556504708) (lf 1130531063107223622) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 126457193447558) (lf 3244301) (lf 786456)))) (node (node (node (node (lf 1204359) (lf 10469670940) (lf 1204359) (lf 1204359)) (node (lf 3825606693) (lf 1130537662458789992) (lf 3825606693) (lf 3825606693)) (lf 1044949476048404616) (lf 3440927)) (node (node (lf 86321394720907) (lf 100062001283126) (lf 86321394720907) (lf 86321394720907)) (node (lf 3288719405) (lf 6789140487533087719438) (lf 3288719405) (lf 3288719405)) (lf 1663131) (lf 3309943)) (node (node (lf 936845489248256140) (lf 738675560569667598) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 135802102669479) (lf 1062963868517138464) (lf 135802102669479) (lf 135802102669479)) (lf 15638257831) (lf 107212987695134)) (node (node (lf 990895282651873428) (lf 936839992360697894) (lf 990895282651873428) (lf 990895282651873428)) (lf 4362592311) (lf 69826975031351) (lf 95667175669776))) (node (node (node (lf 10000343173) (lf 9371765731446508404766) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 828737101985218568) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 8707854109071898132620) (lf 3359031)) (node (node (lf 7527046286980976582794) (lf 17046683734) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751783085) (lf 7674584206371291693076) (lf 106114751783085) (lf 106114751783085)) (lf 8523604055) (lf 107212048171024)) (node (node (lf 46732801187861) (lf 698140415546802196) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558553) (lf 8560181053094384680996) (lf 35737953558553) (lf 35737953558553)) (lf 130307497500845) (lf 12080144436)) (node (node (lf 18144022437905) (lf 1130531061630828592) (lf 18144022437905) (lf 18144022437905)) (lf 12819226783) (lf 1040507) (lf 783712100156669976))) (node (node (node (lf 4765048839) (lf 105564659515436) (lf 4765048839) (lf 4765048839)) (node (lf 103915728511117) (lf 8560081958509419560968) (lf 103915728511117) (lf 103915728511117)) (lf 663569) (lf 3162439)) (node (node (lf 783705509597364358) (lf 1130511267736879112) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282388627) (lf 7674638250666331865110) (lf 12282388627) (lf 12282388627)) (lf 1925351) (lf 13086916632)) (node (node (lf 100615985488007) (lf 1044920335768289302) (lf 100615985488007) (lf 100615985488007)) (node (lf 417835) (lf 8781713119864653971494) (lf 417835) (lf 417835)) (lf 131407344877742) (lf 688195)) (node (node (lf 319523) (lf 891820488761327684) (lf 319523) (lf 319523)) (lf 614467) (lf 3187075) (lf 819754091852234776))) (node (node (node (lf 9731907719) (lf 7527091336166825705524) (lf 9731907719) (lf 9731907719)) (node (lf 91277957943850287122137102) (lf 7674584201973245181964) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 778333) (lf 3490135)) (node (node (lf 44533509398541) (lf 1130494775330652172) (lf 44533509398541) (lf 44533509398541)) (node (lf 9002857885867424759956) (lf 1044926379994693664) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15638241445) (lf 89620667432988)) (node (node (lf 10330428900450345582600) (lf 792723704772952100) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9224227824150015983770) (lf 9076870070726705397868) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7315726385) (lf 9663873040)) (node (node (lf 127005875364007) (lf 1130534361642156102) (lf 127005875364007) (lf 127005875364007)) (lf 13356277897) (lf 3440913) (lf 711654508803112988)))) (node (node (node (node (lf 1335435) (lf 1144000075715575836) (lf 1335435) (lf 1335435)) (node (lf 7046897701) (lf 1130534364192292972) (lf 7046897701) (lf 7046897701)) (lf 44535388872717) (lf 3424553)) (node (node (lf 86321394720901) (lf 112163071557696) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719377) (lf 7674593210272011567118) (lf 3288719377) (lf 3288719377)) (lf 6510321741) (lf 3416479)) (node (node (lf 1543675923) (lf 882790748645785614) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 6789149506826970382372) (lf 135801968320663) (lf 135801968320663)) (lf 16577781959) (lf 878301994438541356)) (node (node (lf 86441664234464075638292494) (lf 1062940781927301158) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 4228309023) (lf 17114783987) (lf 864770299735310352))) (node (node (node (lf 11074117765) (lf 112160789856286) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416781) (lf 6125057697579801018376) (lf 59926672416781) (lf 59926672416781)) (lf 5436399631) (lf 3506487)) (node (node (lf 25840603766799) (lf 698139315229851656) (lf 25840603766799) (lf 25840603766799)) (node (lf 864788446912544912) (lf 9076861015148939018260) (lf 864788446912544912) (lf 864788446912544912)) (lf 8523603999) (lf 89620666875928)) (node (node (lf 85771907383428) (lf 891797948303196180) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362543129) (lf 9002947946860493013028) (lf 4362543129) (lf 4362543129)) (lf 130307833036972) (lf 100066497658934)) (node (node (lf 53328528793617) (lf 1130534360165761072) (lf 53328528793617) (lf 53328528793617)) (lf 35737953509409) (lf 2089087) (lf 85768349646872))) (node (node (node (lf 13355786375) (lf 139649520484396) (lf 13355786375) (lf 13355786375)) (node (lf 6936768500368374268044) (lf 8781587002582412951560) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14027432081) (lf 3293511)) (node (node (lf 1187857) (lf 1130517864806744072) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 8781478923887937257494) (lf 31339638464533) (lf 31339638464533)) (lf 1990891) (lf 548888)) (node (node (lf 100065692762246) (lf 91269867290656) (lf 100065692762246) (lf 100065692762246)) (node (lf 1548459) (lf 9076861030542101807152) (lf 1548459) (lf 1548459)) (lf 7449976937) (lf 1335392)) (node (node (lf 1466531) (lf 1044942876092203076) (lf 1466531) (lf 1466531)) (lf 1728707) (lf 3449251) (lf 12214255640))) (node (node (node (lf 2885787659) (lf 864790090944610356) (lf 2885787659) (lf 2885787659)) (node (lf 105015240155303) (lf 6124994650483552600078) (lf 105015240155303) (lf 105015240155303)) (lf 680011) (lf 3440987)) (node (node (lf 82209907429036952849072136) (lf 1130512367516958732) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633159703) (lf 891809487940616224) (lf 65424633159703) (lf 65424633159703)) (lf 16443547813) (lf 774708756708950046)) (node (node (lf 1286299) (lf 936838892849070116) (lf 1286299) (lf 1286299)) (lf 4362575901) (lf 860241) (lf 7084252365015470014480)) (node (node (lf 1035927981061849222) (lf 1130531063778312272) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1908935) (lf 3162391) (lf 783712103512260636))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7527091322972686172188) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046750245) (lf 1098992668690514000) (lf 7046750245) (lf 7046750245)) (lf 1908933) (lf 3473689)) (node (node (lf 24740957921293) (lf 98962489655348) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971407) (lf 747675606019473422) (lf 131403384971407) (lf 131403384971407)) (lf 1810587) (lf 3473761)) (node (node (lf 114910844559503) (lf 1062934733606715404) (lf 114910844559503) (lf 114910844559503)) (node (lf 93696104730989123407757334) (lf 936849882931986464) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7047274535) (lf 878301993499017246)) (node (node (lf 85835946946058649289785356) (lf 792724804284579878) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12953559213) (lf 16577880275) (lf 7084261372214724771856))) (node (node (node (lf 1089541) (lf 95668115193886) (lf 1089541) (lf 1089541)) (node (lf 7046897673) (lf 6493920521460625080328) (lf 7046897673) (lf 7046897673)) (lf 130306155323589) (lf 3359023)) (node (node (lf 95118293049477) (lf 13690896460) (lf 95118293049477) (lf 95118293049477)) (node (lf 401453) (lf 6493929535256949604372) (lf 401453) (lf 401453)) (lf 14832738461) (lf 3211649)) (node (node (lf 14161207443) (lf 1130517865209397262) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 8560081973902582349860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1908965) (lf 11544059948)) (node (node (lf 999903581552459926) (lf 882802294390292528) (lf 999903581552459926) (lf 999903581552459926)) (lf 12953575607) (lf 16577798329) (lf 79171280338960))) (node (node (node (lf 1105927) (lf 139648580960286) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307602444) (lf 8707601867903835865096) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 12322920488879407054862) (lf 3440961)) (node (node (lf 81604190059559036492267526) (lf 747682759421771784) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105564995944592) (lf 936831191234117654) (lf 105564995944592) (lf 105564995944592)) (lf 942115) (lf 98966985670680)) (node (node (lf 30238650343447) (lf 1130531059751780372) (lf 30238650343447) (lf 30238650343447)) (node (lf 105565532897460) (lf 9076861023945032040484) (lf 105565532897460) (lf 105565532897460)) (lf 8523735087) (lf 107215269396544)) (node (node (lf 35736342732817) (lf 936849887965347896) (lf 35736342732817) (lf 35736342732817)) (lf 869299194305118384) (lf 1148555359906676926) (lf 86867190202392))) (node (node (node (lf 13355901063) (lf 864786792409727022) (lf 13355901063) (lf 13355901063)) (node (lf 26941189316623) (lf 738667307118886924) (lf 26941189316623) (lf 26941189316623)) (lf 64327135043605) (lf 3457359)) (node (node (lf 18143082831881) (lf 1071941932593037320) (lf 18143082831881) (lf 18143082831881)) (node (lf 99517816152213) (lf 828752495148040224) (lf 99517816152213) (lf 99517816152213)) (lf 8929278100447367282850) (lf 810737553593761820)) (node (node (lf 18143619751945) (lf 114359611818016) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564827) (lf 9076861041537218084932) (lf 1564827) (lf 1564827)) (lf 7449944145) (lf 17047249022)) (node (node (lf 1026919682631049378) (lf 1130534361507938372) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 13758931077) (lf 3211529) (lf 688152)))) (node (node (node (node (lf 1335429) (lf 9371810766343270563868) (lf 1335429) (lf 1335429)) (node (lf 3825524745) (lf 1130533264412213352) (lf 3825524745) (lf 3825524745)) (lf 1712265) (lf 3473693)) (node (node (lf 81000833945388945089052676) (lf 864791190456238134) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651726) (lf 1044913185855111182) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1826971) (lf 3482023)) (node (node (lf 792713258540826760) (lf 698140415144149006) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105015777091751) (lf 936856480001851424) (lf 105015777091751) (lf 105015777091751)) (lf 16040927463) (lf 918841536971112478)) (node (node (lf 103914386137229) (lf 1130511269750145062) (lf 103914386137229) (lf 103914386137229)) (lf 12684992669) (lf 13724904574675183108148) (lf 774698307187736592))) (node (node (node (lf 4630618117) (lf 7527091324072197799966) (lf 4630618117) (lf 4630618117)) (node (lf 11745468587) (lf 738665108095631368) (lf 11745468587) (lf 11745468587)) (lf 8707854109071898132676) (lf 3522863)) (node (node (lf 6346382602072256233604) (lf 786516) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 532529) (lf 1044916484389994516) (lf 532529) (lf 532529)) (lf 8523620447) (lf 918841536031588368)) (node (node (lf 29139004497941) (lf 1130533258372415502) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655861) (lf 8707691955289546227748) (lf 3825655861) (lf 3825655861)) (lf 16040943787) (lf 918833290969448500)) (node (node (lf 18144022470673) (lf 936845489918836784) (lf 18144022470673) (lf 18144022470673)) (lf 12819292335) (lf 2007225) (lf 1143993478645809168))) (node (node (node (lf 4764803079) (lf 98967589650476) (lf 4764803079) (lf 4764803079)) (node (lf 103915728511141) (lf 8560036922513145774088) (lf 103915728511141) (lf 103915728511141)) (lf 663629) (lf 3227973)) (node (node (lf 96217938911367) (lf 828747552714588168) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282405043) (lf 8560027923010472411158) (lf 12282405043) (lf 12282405043)) (lf 1990885) (lf 105564055535640)) (node (node (lf 84023517438318590189256710) (lf 747682760361295894) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 516147) (lf 8707691956389057855526) (lf 516147) (lf 516147)) (lf 140203773452463) (lf 112156629106755)) (node (node (lf 53328528744465) (lf 1062950677531951160) (lf 53328528744465) (lf 53328528744465)) (lf 106115490054320) (lf 8523620417) (lf 11543085080))) (node (node (node (lf 1677795333) (lf 11677728814) (lf 1677795333) (lf 1677795333)) (node (lf 91277957943850287122169894) (lf 882782497342226444) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12618104422856248672326) (lf 3408215)) (node (node (lf 26939175837705) (lf 85221546655756) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702591025317) (lf 792724797103849504) (lf 134702591025317) (lf 134702591025317)) (lf 7315693637) (lf 878307490923020316)) (node (node (lf 84626873552489231146975240) (lf 130852286480416) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1400987) (lf 9076861048134287851600) (lf 1400987) (lf 1400987)) (lf 7449747505) (lf 810727101253746704)) (node (node (lf 1368103) (lf 1062958374113345606) (lf 1368103) (lf 1368103)) (lf 14027382981) (lf 3244303) (lf 139646433230872)))) (node (node (node (node (lf 1335431) (lf 85768350122012) (lf 1335431) (lf 1335431)) (node (lf 3288637449) (lf 1108013062084804712) (lf 3288637449) (lf 3288637449)) (lf 630859) (lf 3473695)) (node (node (lf 112709673787531) (lf 12214517814) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941189365777) (lf 7674584203072756809742) (lf 26941189365777) (lf 26941189365777)) (lf 9224371956932425629850) (lf 3449251)) (node (node (lf 936845489248256136) (lf 747682759824424974) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 135802102669463) (lf 1071971067906097184) (lf 135802102669463) (lf 135802102669463)) (lf 16577847527) (lf 10940039198)) (node (node (lf 990895282651873420) (lf 1130517866820010022) (lf 990895282651873420) (lf 990895282651873420)) (lf 4362592303) (lf 13798732086116386390102) (lf 98965710602256))) (node (node (node (lf 11074084997) (lf 7527136360068471586846) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 936823494652723208) (lf 1417261) (lf 1417261)) (lf 8707854107422429315212) (lf 3408183)) (node (node (lf 7527046286980775231620) (lf 17046683744) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318524526737) (lf 6789194534027151147028) (lf 97318524526737) (lf 97318524526737)) (lf 6376054815) (lf 10939924496)) (node (node (lf 99516339626131) (lf 738675560972320788) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655833) (lf 8560226089090658467876) (lf 3825655833) (lf 3825655833)) (lf 130307833233612) (lf 864791188510081078)) (node (node (lf 35736342749209) (lf 1062946279485440048) (lf 35736342749209) (lf 35736342749209)) (lf 17114325167) (lf 2089211) (lf 810733698323546136))) (node (node (node (lf 9597689991) (lf 112161729380396) (lf 9597689991) (lf 9597689991)) (node (lf 130304812916909) (lf 7674674271766769500168) (lf 130304812916909) (lf 130304812916909)) (lf 6510223437) (lf 3211591)) (node (node (lf 783713206245908618) (lf 891797947497889800) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16308953267) (lf 7305739397988488773654) (lf 16308953267) (lf 16308953267)) (lf 1990887) (lf 13086933016)) (node (node (lf 819742003734659206) (lf 1062934734277804054) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 94905178124558540946620442) (lf 9076861025044543668262) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 139654017663150) (lf 1597524)) (node (node (lf 1351843) (lf 1130512371275055172) (lf 1351843) (lf 1351843)) (lf 680003) (lf 3195139) (lf 98962489376792))) (node (node (node (lf 9731907717) (lf 819754094670823476) (lf 9731907717) (lf 9731907717)) (node (lf 97318524510375) (lf 9076861010750892507148) (lf 97318524510375) (lf 97318524510375)) (lf 761939) (lf 3539287)) (node (node (lf 26940249612297) (lf 792718755963994124) (lf 26940249612297) (lf 26940249612297)) (node (lf 9002857884217955877012) (lf 1062940778772611104) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16443613413) (lf 85768349966364)) (node (node (lf 237595) (lf 828752501791981604) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 9076897092324469669996) (lf 1548349) (lf 1548349)) (lf 893009) (lf 5829873768000938803216)) (node (node (lf 819750800901554310) (lf 1130537660177088582) (lf 819750800901554310) (lf 819750800901554310)) (lf 1712327) (lf 3457297) (lf 711654509474201628)))) (node (node (node (node (lf 1597579) (lf 139648446742556) (lf 1597579) (lf 1597579)) (node (lf 7046733833) (lf 1099008061853302892) (lf 7046733833) (lf 7046733833)) (lf 59928820162573) (lf 3391789)) (node (node (lf 95117487743109) (lf 12885590080) (lf 95117487743109) (lf 95117487743109)) (node (lf 401455) (lf 8781587005880947834894) (lf 401455) (lf 401455)) (lf 6510321693) (lf 3383707)) (node (node (lf 82814444134824463330082835) (lf 1130511268139532302) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7010591510958326464662) (lf 7674593222366639472676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16577781927) (lf 864785697394393132)) (node (node (lf 86441664369572614550798358) (lf 1130533259983028262) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8523341879) (lf 17114783975) (lf 105562780467216))) (node (node (node (lf 13221601413) (lf 10603905054) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 6493992579054663139336) (lf 59926403915789) (lf 59926403915789)) (lf 7449747471) (lf 3391803)) (node (node (lf 2080514063) (lf 698140414741495816) (lf 2080514063) (lf 2080514063)) (node (lf 105564995961004) (lf 738672804677025814) (lf 105564995961004) (lf 105564995961004)) (lf 17114587295) (lf 107212852920344)) (node (node (lf 98966046916740) (lf 1130512368053829652) (lf 98966046916740) (lf 98966046916740)) (node (lf 106115288719541) (lf 9076734923155465437220) (lf 106115288719541) (lf 106115288719541)) (lf 1067481769849749676) (lf 12215148598)) (node (node (lf 53330676293663) (lf 1107982275759226928) (lf 53330676293663) (lf 53330676293663)) (lf 96716463925156082222497824) (lf 115457101795695841518534718) (lf 10469212184))) (node (node (node (lf 10134610055) (lf 810743596881182766) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488486564) (lf 8707908112678497615880) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027423888) (lf 3342663)) (node (node (lf 9346855575561) (lf 1044920334828765192) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864341) (lf 8781587010278994346006) (lf 64325255864341) (lf 64325255864341)) (lf 1925315) (lf 1597464)) (node (node (lf 100066162565254) (lf 96767425511456) (lf 100066162565254) (lf 100066162565254)) (node (lf 1548443) (lf 8560226100085774745656) (lf 1548443) (lf 1548443)) (lf 909421) (lf 786499)) (node (node (lf 1351717) (lf 1130531062973005892) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 3482023) (lf 105559559241752))) (node (node (node (lf 9597722763) (lf 105565196386356) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 6789077437138304417806) (lf 97318524477583) (lf 97318524477583)) (lf 104576584825608356753915930) (lf 3318163)) (node (node (lf 82209907429036952849055752) (lf 936833944040112140) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 93694038668630720082395158) (lf 936845484885409824) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15369543845) (lf 783715955963707422)) (node (node (lf 1302683) (lf 1130517866685792292) (lf 1302683) (lf 1302683)) (lf 4094074925) (lf 860209) (lf 7526974222785304559632)) (node (node (lf 8486322024707295297670) (lf 1062963871671484496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1630345) (lf 3277079) (lf 95667980976156))))) (node (node (node (node (node (lf 1106053) (lf 100066027552796) (lf 1106053) (lf 1106053)) (node (lf 3825606695) (lf 1130537660848177232) (lf 3825606695) (lf 3825606695)) (lf 1613961) (lf 3375389)) (node (node (lf 42333143965709) (lf 12080300084) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384938639) (lf 792711602964267022) (lf 131403384938639) (lf 131403384938639)) (lf 1827027) (lf 3514795)) (node (node (lf 97316510998665) (lf 1071941932861472780) (lf 97316510998665) (lf 97316510998665)) (node (lf 93696104730988573316399126) (lf 1044936275599491104) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 7449927751) (lf 864780749256523806)) (node (node (lf 85837127537679366701088780) (lf 1130500274633703462) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12953559197) (lf 16577880243) (lf 711647912404434960))) (node (node (node (lf 872488965) (lf 6715425577628246376478) (lf 872488965) (lf 872488965)) (node (lf 10920940896786848186376) (lf 6789068426640514777096) (lf 10920940896786848186376) (lf 10920940896786848186376)) (lf 130306155323533) (lf 3408175)) (node (node (lf 112710479093893) (lf 13690912844) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416605713) (lf 6789077440436839301140) (lf 35737416605713) (lf 35737416605713)) (lf 1826911) (lf 107212047581200)) (node (node (lf 7748434236364146507923) (lf 1044920335231418382) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 8707655926492527198244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7449976939) (lf 810743601377476654)) (node (node (lf 999903581552459918) (lf 1130511270421233712) (lf 999903581552459918) (lf 999903581552459918)) (lf 12953575599) (lf 2023609) (lf 9664364560))) (node (node (node (lf 1006706695) (lf 783720899605282860) (lf 1006706695) (lf 1006706695)) (node (lf 97318390292645) (lf 6494001586253917896712) (lf 97318390292645) (lf 97318390292645)) (lf 12322920488879004368910) (lf 3547567)) (node (node (lf 87420906365067) (lf 1130494775062216712) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466419) (lf 1062931982679539734) (lf 1466419) (lf 1466419)) (lf 106994141370981130044981282) (lf 107214463729688)) (node (node (lf 47830836387863) (lf 1062934734143586324) (lf 47830836387863) (lf 47830836387863)) (node (lf 516157) (lf 8560081975002093977638) (lf 516157) (lf 516157)) (lf 909359) (lf 12886237248)) (node (node (lf 53328528777233) (lf 1130517868027969592) (lf 53328528777233) (lf 53328528777233)) (lf 106115624304824) (lf 9408965512754617893054) (lf 86867861291032))) (node (node (node (lf 13356032135) (lf 105564793733166) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060943) (lf 747674506507845644) (lf 61026184060943) (lf 61026184060943)) (lf 12544200348022960848916) (lf 3539279)) (node (node (lf 26940249612303) (lf 1130534357481406472) (lf 26940249612303) (lf 26940249612303)) (node (lf 103916265447589) (lf 936838887815544864) (lf 103916265447589) (lf 103916265447589)) (lf 7315726437) (lf 878300893853155356)) (node (node (lf 31338296188949) (lf 138002668584992) (lf 31338296188949) (lf 31338296188949)) (node (lf 2056383) (lf 8781713137456840015942) (lf 2056383) (lf 2056383)) (lf 7449944113) (lf 702640708586242064)) (node (node (lf 1026915284114751620) (lf 1130517868967493702) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1026932878448541828) (lf 3326217) (lf 6443155480)))) (node (node (node (node (lf 1597573) (lf 918820092333621276) (lf 1597573) (lf 1597573)) (node (lf 7046897703) (lf 1071984265065775208) (lf 7046897703) (lf 7046897703)) (lf 15638077577) (lf 3359007)) (node (node (lf 81000834017446539126980612) (lf 105565330604086) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 1062927584633028622) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1728667) (lf 3309941)) (node (node (lf 936828446616682632) (lf 85221680873486) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135802505339063) (lf 1062957271447273504) (lf 135802505339063) (lf 135802505339063)) (lf 16577798375) (lf 107212987613214)) (node (node (lf 846763051944411276) (lf 891803996086911014) (lf 846763051944411276) (lf 846763051944411276)) (lf 864795044384964764) (lf 16443547829) (lf 94567664025616))) (node (node (node (lf 4630683653) (lf 819742000042917918) (lf 4630683653) (lf 4630683653)) (node (lf 11611234443) (lf 747672307484590088) (lf 11611234443) (lf 11611234443)) (lf 8117504253868195217548) (lf 3391797)) (node (node (lf 7526974222789667537028) (lf 17046683732) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 401425) (lf 6493992585651732906004) (lf 401425) (lf 401425)) (lf 6510338079) (lf 107212048089104)) (node (node (lf 46731190542357) (lf 1071941932995690510) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772813337) (lf 7674728330355460833316) (lf 31339772813337) (lf 31339772813337)) (lf 1941613) (lf 98966986031156)) (node (node (lf 35736342749213) (lf 1130517867491098672) (lf 35736342749213) (lf 35736342749213)) (lf 12819292319) (lf 1908921) (lf 139647641436176))) (node (node (node (lf 4764852231) (lf 100067101294636) (lf 4764852231) (lf 4764852231)) (node (lf 97318390243469) (lf 8707610875103090622472) (lf 97318390243469) (lf 97318390243469)) (lf 794705) (lf 3293509)) (node (node (lf 6420178585566483398790) (lf 1130504670667014152) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12148170899) (lf 8707601875600417259542) (lf 12148170899) (lf 12148170899)) (lf 1876163) (lf 112161125400600)) (node (node (lf 84023517546404981246148614) (lf 792718756635082774) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516139) (lf 8560226090190170095654) (lf 516139) (lf 516139)) (lf 139654017663206) (lf 13691543628)) (node (node (lf 53330676293657) (lf 1071957876786708536) (lf 53330676293657) (lf 53330676293657)) (lf 565315) (lf 794689) (lf 95663954444312))) (node (node (node (lf 1677860873) (lf 1144009971320225838) (lf 1677860873) (lf 1677860873)) (node (lf 91277957880799342247591950) (lf 936825693675978764) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 12617996332616565440534) (lf 3424599)) (node (node (lf 44531361882121) (lf 738675560435449868) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025301) (lf 828753594659684384) (lf 134702591025301) (lf 134702591025301)) (lf 7852564549) (lf 918841536836894748)) (node (node (lf 10330428900450345598996) (lf 138004682096672) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2056363) (lf 8781713156148537688168) (lf 2056363) (lf 2056363)) (lf 893033) (lf 864770297587499024)) (node (node (lf 3691372583) (lf 1130533262130511942) (lf 3691372583) (lf 3691372583)) (lf 1630405) (lf 3375377) (lf 17046683672)))) (node (node (node (node (lf 1597575) (lf 10469687324) (lf 1597575) (lf 1597575)) (node (lf 7046832165) (lf 1130538761970434152) (lf 7046832165) (lf 7046832165)) (lf 1679437) (lf 3490079)) (node (node (lf 95118293049483) (lf 12214599734) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288719405) (lf 8560027918612425900046) (lf 3288719405) (lf 3288719405)) (lf 1810525) (lf 3187075)) (node (node (lf 936845489248239752) (lf 792718756098211854) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135801968418967) (lf 1062977062656868384) (lf 135801968418967) (lf 135801968418967)) (lf 16040911047) (lf 10603749406)) (node (node (lf 8117414155484147122316) (lf 1044926383417786406) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4362592287) (lf 13798700558169410289718) (lf 819734303461523472))) (node (node (node (lf 13221568645) (lf 864777996316704798) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 1044909887320227848) (lf 26941055082509) (lf 26941055082509)) (lf 8707854109071898083468) (lf 3424567)) (node (node (lf 7527046286980976582788) (lf 698134917183275016) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 106114751783057) (lf 8707655917696434176020) (lf 106114751783057) (lf 106114751783057)) (lf 1040479) (lf 13087408144)) (node (node (lf 99516339626117) (lf 747682760227078164) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543157) (lf 8707800041680603316260) (lf 4362543157) (lf 4362543157)) (lf 130307833233580) (lf 107214598209590)) (node (node (lf 53328528793625) (lf 1130533260654116912) (lf 53328528793625) (lf 53328528793625)) (lf 17114325151) (lf 2056435) (lf 864776894657298456))) (node (node (node (lf 10134560903) (lf 11543429164) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577741) (lf 8560117987306438590472) (lf 130304007577741) (lf 130304007577741)) (lf 53331750395921) (lf 3227975)) (node (node (lf 783713206245908614) (lf 1130512367248523272) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8929043885775664726162) (lf 8560117995003019984918) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1892547) (lf 10939531288)) (node (node (lf 86871553228934) (lf 1071941933532561430) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564861) (lf 8781713125362212110384) (lf 1564861) (lf 1564861)) (lf 139654017630382) (lf 704579)) (node (node (lf 1368227) (lf 936856485035114564) (lf 1368227) (lf 1368227)) (lf 1614019) (lf 3219847) (lf 12080021528))) (node (node (node (lf 79174032212100) (lf 100067638165556) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318524510351) (lf 675618011578810382) (lf 97318524510351) (lf 97318524510351)) (lf 761931) (lf 3359067)) (node (node (lf 44533509398537) (lf 1130500272888872972) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499191) (lf 1071947978161569824) (lf 1499191) (lf 1499191)) (lf 15906676933) (lf 107212853477404)) (node (node (lf 253979) (lf 891802896575283236) (lf 253979) (lf 253979)) (lf 4362575925) (lf 892977) (lf 6420169578360718196752)) (node (node (lf 1035927981531652258) (lf 1130538759688732742) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 15638077639) (lf 3490065) (lf 86871887822876)))) (node (node (node (node (lf 1335443) (lf 774706003769131038) (lf 1335443) (lf 1335443)) (node (lf 3825606665) (lf 1108015261108060268) (lf 3825606665) (lf 3825606665)) (lf 59928551661581) (lf 3440941)) (node (node (lf 112709673787525) (lf 12885606464) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416622097) (lf 8781713106670514438158) (lf 35737416622097) (lf 35737416622097)) (lf 6241820749) (lf 3441023)) (node (node (lf 10134659219) (lf 891797947900542990) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 8560036937906308562980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15503777959) (lf 918828892922937388)) (node (node (lf 86441664369572614550798350) (lf 1130534359494672422) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 4228243487) (lf 17114783927) (lf 9371810759746200797200))) (node (node (node (lf 11074183301) (lf 1144001175227121694) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651620) (lf 6789140484234552836104) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5033746447) (lf 3473723)) (node (node (lf 3154255887) (lf 85221278220296) (lf 3154255887) (lf 3154255887)) (node (lf 97318457409680) (lf 747680004065984534) (lf 97318457409680) (lf 97318457409680)) (lf 6510223393) (lf 89620801110040)) (node (node (lf 1237015) (lf 936833944576983060) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 8707908128071660404772) (lf 12416639157) (lf 12416639157)) (lf 130307430383788) (lf 918841539252813888)) (node (node (lf 18143888220177) (lf 882806692436803640) (lf 18143888220177) (lf 18143888220177)) (lf 106115691389105) (lf 140204310388927) (lf 1144000075715018776))) (node (node (node (lf 11208351879) (lf 98967723868206) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488486540) (lf 8781713103371979554824) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 5839167571) (lf 3391821)) (node (node (lf 18143082831885) (lf 1130531058946473992) (lf 18143082831885) (lf 18143082831885)) (node (lf 93089501971846011145191444) (lf 9076861016248450646038) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1925283) (lf 734173611149213724)) (node (node (lf 18143619768341) (lf 101165472088096) (lf 18143619768341) (lf 18143619768341)) (node (lf 2056381) (lf 8707908139066776682552) (lf 2056381) (lf 2056381)) (lf 7449976913) (lf 1597536)) (node (node (lf 3557138469) (lf 1062957274601717828) (lf 3557138469) (lf 3557138469)) (lf 11953940561512599404548) (lf 3514795) (lf 12885426200))) (node (node (node (lf 11476787339) (lf 918833286473154612) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221927) (lf 8559964868217642598414) (lf 131403519221927) (lf 131403519221927)) (lf 1827037) (lf 3375457)) (node (node (lf 79724190736521) (lf 1130517865075179532) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855654) (lf 1044931877552914464) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 9003074085041038983332) (lf 810737553727979550)) (node (node (lf 1269907) (lf 1044925283906158628) (lf 1269907) (lf 1269907)) (lf 4094074909) (lf 7047094321) (lf 702640713149677584)) (node (node (lf 3288653861) (lf 1130533262801600592) (lf 3288653861) (lf 3288653861)) (lf 15637995657) (lf 3375385) (lf 6715425576528734748700))))) (node (node (node (node (node (lf 1138821) (lf 864776896805077020) (lf 1138821) (lf 1138821)) (node (lf 3288653833) (lf 1130538760359821392) (lf 3288653833) (lf 3288653833)) (lf 15637979273) (lf 3391773)) (node (node (lf 42334217707533) (lf 12080382004) (lf 42334217707533) (lf 42334217707533)) (node (lf 7010555477762724118670) (lf 828740400520101902) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1827019) (lf 3162467)) (node (node (lf 114910844559501) (lf 1130534357749841932) (lf 114910844559501) (lf 114910844559501)) (node (lf 101717107957927) (lf 1062950674377408544) (lf 101717107957927) (lf 101717107957927)) (lf 7449927719) (lf 864777994370547742)) (node (node (lf 85837127663781805736280084) (lf 828753601303609382) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12685058221) (lf 9224480056519836713138) (lf 86871082516496))) (node (node (node (lf 1409359877) (lf 810734800788160542) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 6051207670890045292552) (lf 1400875) (lf 1400875)) (lf 121509793800333) (lf 3457327)) (node (node (lf 112711552835717) (lf 13690994764) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288702993) (lf 792714901499150356) (lf 3288702993) (lf 3288702993)) (lf 6510338135) (lf 878287698908119056)) (node (node (lf 1220629) (lf 1130531059349127182) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 7674674287159932289060) (lf 1515577) (lf 1515577)) (lf 16040960235) (lf 11678277678)) (node (node (lf 8191210140077751713934) (lf 891809493645049904) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12953575583) (lf 2007273) (lf 9664380944))) (node (node (node (lf 1543577607) (lf 95669054717996) (lf 1543577607) (lf 1543577607)) (node (lf 97318390292621) (lf 6789149491433807593480) (lf 97318390292621) (lf 97318390292621)) (lf 1712209) (lf 3178821)) (node (node (lf 87420906365063) (lf 792718755695558664) (lf 87420906365063) (lf 87420906365063)) (node (lf 3691421747) (lf 6789140491931134230550) (lf 3691421747) (lf 3691421747)) (lf 1892581) (lf 100066497314840)) (node (node (lf 47832447000599) (lf 1130534358286712852) (lf 47832447000599) (lf 47832447000599)) (node (lf 499763) (lf 7674674288259443916838) (lf 499763) (lf 499763)) (lf 8523735087) (lf 12885450816)) (node (node (lf 53330676293661) (lf 1044936279022436408) (lf 53330676293661) (lf 53330676293661)) (lf 106115624304816) (lf 1040481) (lf 10603446296))) (node (node (node (lf 1122313) (lf 112161863598126) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 792710503452639244) (lf 61026049777679) (lf 61026049777679)) (lf 65426781003847) (lf 3391829)) (node (node (lf 44532435656719) (lf 1098963530357309448) (lf 44532435656719) (lf 44532435656719)) (node (lf 103916265447573) (lf 1044925280483049504) (lf 103916265447573) (lf 103916265447573)) (lf 7852597349) (lf 878301993364799516)) (node (node (lf 31337759285257) (lf 127553751547936) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466539) (lf 9076861042636729712710) (lf 1466539) (lf 1466539)) (lf 909393) (lf 711647907975200784)) (node (node (lf 1026919682161262724) (lf 1044943975603830854) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 12027736550504384708614) (lf 3195149) (lf 704536)))) (node (node (node (node (lf 1138823) (lf 112160655638556) (lf 1138823) (lf 1138823)) (node (lf 7046750217) (lf 1130534363923857512) (lf 7046750217) (lf 7046750217)) (lf 1908873) (lf 3408159)) (node (node (lf 81000834017453136398098436) (lf 112162400469046) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1450033) (lf 1107963581577822222) (lf 1450033) (lf 1450033)) (lf 2056395) (lf 3252619)) (node (node (lf 7674638247921714299016) (lf 137998239006734) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 101717107859607) (lf 1044949469739221024) (lf 101717107859607) (lf 101717107859607)) (lf 15638257863) (lf 89620801650718)) (node (node (lf 990878240020267148) (lf 1130512369261789222) (lf 990878240020267148) (lf 990878240020267148)) (lf 1564735) (lf 2023543) (lf 783705506442493968))) (node (node (node (lf 9463472261) (lf 100066161770526) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 792708304429383688) (lf 15772000427) (lf 15772000427)) (lf 8707800064226900869260) (lf 3424565)) (node (node (lf 7527046280383705464964) (lf 786518) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477585) (lf 6789140490831622602772) (lf 4362477585) (lf 4362477585)) (lf 778327) (lf 79171280199696)) (node (node (lf 46732801155093) (lf 1130534357884059662) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543159) (lf 7674737337554715590692) (lf 4362543159) (lf 4362543159)) (lf 7315497005) (lf 12080930868)) (node (node (lf 53328528793629) (lf 1044931880975925296) (lf 53328528793629) (lf 53328528793629)) (lf 17114325175) (lf 135256306679992) (lf 711654505045000216))) (node (node (node (lf 4764917767) (lf 864785692898099244) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577765) (lf 6789194527430081380360) (lf 130304007577765) (lf 130304007577765)) (lf 6510223377) (lf 3342661)) (node (node (lf 711647915559436422) (lf 882790748243132424) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308936883) (lf 6789149499130388987926) (lf 16308936883) (lf 16308936883)) (lf 1876131) (lf 112163272884248)) (node (node (lf 100615985488019) (lf 891797948437413910) (lf 100615985488019) (lf 100615985488019)) (node (lf 1007679) (lf 8707908129171172032550) (lf 1007679) (lf 1007679)) (lf 1144045712696983726) (lf 1144026468625399884)) (node (node (lf 53330676293649) (lf 1130534360702631992) (lf 53330676293649) (lf 53330676293649)) (lf 581699) (lf 211114689036352) (lf 11677319192))) (node (node (node (lf 9739988966106397196292) (lf 139649654702126) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 91277957943850287122169870) (lf 1062926485121400844) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 12618104422856248672278) (lf 3473751)) (node (node (lf 26940249612301) (lf 747682759690207244) (lf 26940249612301) (lf 26940249612301)) (node (lf 103915996881045) (lf 936839987327189024) (lf 103915996881045) (lf 103915996881045)) (lf 15906709733) (lf 107212853379100)) (node (node (lf 10330428900450345598984) (lf 747687708499165220) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2056347) (lf 9076861061328427384936) (lf 2056347) (lf 2056347)) (lf 7315726417) (lf 79171279847440)) (node (node (lf 100617059360903) (lf 1071965573368102982) (lf 100617059360903) (lf 100617059360903)) (lf 15637995717) (lf 3408145) (lf 7084261378811794538524)))) (node (node (node (node (lf 1204363) (lf 10469769244) (lf 1204363) (lf 1204363)) (node (lf 3825508361) (lf 1071986464089030764) (lf 3825508361) (lf 3825508361)) (lf 59928820162629) (lf 3522847)) (node (node (lf 112710479093899) (lf 139650191573046) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362477615) (lf 8781388847497343172622) (lf 4362477615) (lf 4362477615)) (lf 6510321749) (lf 3219847)) (node (node (lf 1204243) (lf 828747553117241358) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 6494001601647080685604) (lf 105015642742935) (lf 105015642742935)) (lf 16040911015) (lf 13087522846)) (node (node (lf 18144022421519) (lf 1130531060959739942) (lf 18144022421519) (lf 18144022421519)) (lf 4228309039) (lf 113039213249465437307715638) (lf 100065222246416))) (node (node (node (lf 10000375941) (lf 105563719991326) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416805) (lf 1062924286098145288) (lf 59926672416805) (lf 59926672416805)) (lf 7449747527) (lf 3473719)) (node (node (lf 1171471) (lf 698136016694919176) (lf 1171471) (lf 1171471)) (node (lf 106114751766673) (lf 8707691946493453205524) (lf 106114751766673) (lf 106114751766673)) (lf 778271) (lf 1144021517400522768)) (node (node (lf 810733704834072708) (lf 792718756500865044) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825639449) (lf 8781587017975575740452) (lf 3825639449) (lf 3825639449)) (lf 1067481769849749676) (lf 107214598225974)) (node (node (lf 35736342749201) (lf 1071953478740197424) (lf 35736342749201) (lf 35736342749201)) (lf 1581121) (lf 2056427) (lf 85767544340504))) (node (node (node (lf 11208302727) (lf 11543511084) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 8707691939896383438856) (lf 130303739076749) (lf 130303739076749)) (lf 6510223377) (lf 3260743)) (node (node (lf 783713206178758790) (lf 936833943771676680) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482805) (lf 8707691947592964833302) (lf 1482805) (lf 1482805)) (lf 1892515) (lf 1335320)) (node (node (lf 100066162565266) (lf 90170355646496) (lf 100066162565266) (lf 100066162565266)) (node (lf 1548467) (lf 9003074054247129382960) (lf 1548467) (lf 1548467)) (lf 1144045712696983726) (lf 786467)) (node (node (lf 1400995) (lf 1130517868833275972) (lf 1400995) (lf 1400995)) (lf 1630403) (lf 3318163) (lf 100062001020952))) (node (node (node (lf 1006739467) (lf 9371765743541136310324) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221931) (lf 6051207674188580175886) (lf 131403519221931) (lf 131403519221931)) (lf 1007709) (lf 3391835)) (node (node (lf 82209907429036952849072140) (lf 891797947766325260) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424767508503) (lf 828759092217905184) (lf 65424767508503) (lf 65424767508503)) (lf 15906676901) (lf 10940022812)) (node (node (lf 221203) (lf 1130512369127571492) (lf 221203) (lf 221203)) (lf 4362575917) (lf 7315529777) (lf 6641530507245635469328)) (node (node (lf 1035923583015338118) (lf 1044949473161969744) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14027382921) (lf 3391763) (lf 94568469331996)))) (node (node (node (node (lf 1597587) (lf 94568603549726) (lf 1597587) (lf 1597587)) (node (lf 7046897713) (lf 1130538762238869612) (lf 7046897713) (lf 7046897713)) (lf 100344827939109294114947084) (lf 3457325)) (node (node (lf 95118293082253) (lf 12885688384) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719377) (lf 9076861011850404134926) (lf 3288719377) (lf 3288719377)) (lf 6241820701) (lf 3473791)) (node (node (lf 12013707411) (lf 1130512367651176462) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 8707610890496253411364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1908841) (lf 918841537910636588)) (node (node (lf 122606218043535) (lf 828759098861748272) (lf 122606218043535) (lf 122606218043535)) (lf 8523341871) (lf 16577896633) (lf 918813495263854608))) (node (node (node (lf 13221666949) (lf 10603986974) (lf 13221666949) (lf 13221666949)) (node (lf 90673421184014633310388236) (lf 7674584199774221926408) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 7449665551) (lf 3350935)) (node (node (lf 2080497675) (lf 137997836353544) (lf 2080497675) (lf 2080497675)) (node (lf 864788446912544912) (lf 792716001010778134) (lf 864788446912544912) (lf 864788446912544912)) (lf 12986944728738600452128) (lf 107212987154456)) (node (node (lf 17044108140563) (lf 1130517865612050452) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953526455) (lf 8781695104366632828964) (lf 12953526455) (lf 12953526455)) (lf 1957999) (lf 105558888177728)) (node (node (lf 35736342732825) (lf 891813891691561016) (lf 35736342732825) (lf 35736342732825)) (lf 106115557171377) (lf 1148555360443678910) (lf 810734797835190296))) (node (node (node (lf 13355835527) (lf 819750796135940142) (lf 13355835527) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 9076861008551869251592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 5839151123) (lf 3457357)) (node (node (lf 26939175854093) (lf 1062934733338279944) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973740197) (lf 747687700647411744) (lf 101716973740197) (lf 101716973740197)) (lf 1990851) (lf 878288799225069596)) (node (node (lf 13745439023113) (lf 138001057775648) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564851) (lf 8781713129760258621496) (lf 1564851) (lf 1564851)) (lf 7449976881) (lf 17046986878)) (node (node (lf 125906229502117) (lf 1130533261996294212) (lf 125906229502117) (lf 125906229502117)) (lf 11953940565910645915652) (lf 3547567) (lf 1144019866924613656))) (node (node (node (lf 7453250302387237781643) (lf 112162266251316) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155279) (lf 8781325797102559870990) (lf 105015240155279) (lf 105015240155279)) (lf 1810635) (lf 3408225)) (node (node (lf 97316511015053) (lf 1044920335097200652) (lf 97316511015053) (lf 97316511015053)) (node (lf 93696104730989123407855638) (lf 1071953475719790624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1892455) (lf 878300893987373086)) (node (node (lf 1269899) (lf 1062939682415673380) (lf 1269899) (lf 1269899)) (lf 4094009373) (lf 663601) (lf 85771570872336)) (node (node (lf 3825524773) (lf 1071971070926241872) (lf 3825524773) (lf 3825524773)) (lf 1712325) (lf 3408153) (lf 810733701276532764))))))
set_option maxRecDepth 524288 in
private def p18239 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc8c32b86890bf611a40ea851f12f21b4c208803f015e07dc0f984c705ea0f940a68117004204e404bc4a3012d02be59780bf147e083c58d84c104aa2c82001cb2f0ba6000c5998b3a800702fc51f820f16360174549800502be0f3c19184690ca6000c34b80db0c9202bc5384b33817e28fc1078b1b03aa088c59384c116420c4428d825503e9174e51f815f023202fc59783cf041e2c6c0ea8223164e1304590850916760c8c23486570d1217ec0a682f50ba514260ea85088ccf1a64333469588c61a161e683de8bf30c3c03085d384aa07ca272c561166d07ee03081d5063207ea12ac27b04fa303a057c0d909822c8451f80bf001e139405782548b1707542c54595809216540ea8b1a8b2b01240238b1b1592162e18786848a13146c60b44c18af602fa17bc4ed08c6162a05fcb33166a02fc2d680651636016451f820b164d052e17c8594817f2ccc59a85ad017d000e0138119000601ba05fc40f165e28fc5938c1d164e0f3c0218ac90b42169c59d8b390a1211a417b83230b021652001c5e10d2a17e42f2863f0cb6178c34b85d3079e0f9c0a584c1017e000a60ec06104162c6a59acb35147e103c5994c13899215422cac65918261652262c5250989306e13d8bae884f135426b80208843109c21084928b27171c2c94b35966a2cca2cbc509079e0c8c23486590b2e304e33d86908baf175c3264b3587f22cd25eecbdd00dd2cd65978b350a222c6c1058c12966b16b4593820b043a2c6c59081d5166a07da60cc5270a6d305e18881f8982b149c2a84c138b5a2c9a608c5f50c1d2f765ee8648966b2cd413d8c0f966e10fc5494c0983aa07e259ac27d175d10a61da84bb03450f76128824706e10bb6002801105da04ea12ac56d166902be12a80af082a10a4596802907b91396002800f09ca2cd42748255165a10a4057435f879a013c234832306be0532347c16115c90d7e60486568647142423483e686430c841af83228bd71a3c2f54c0d801200140a94c0b800a0552604c6890bf5301e2ce81568d0b01943424c05890211f41d785c082b700bc03a800f015d055e0ad801102ad300e2ce8bb0980330046018ae7042e2c12601c21b04462b8a600ca3514620864515455583a600e40f0453d823a04da04bc017012e155229cc53d099214e230fc68b0c3d2ffe114826e861b13ec0f44309861a0c241b84bfd823a05525fdc451017a151454d4bf9874e0f125fbc11d02752fd603d80d097e701ec05747df8b8e1f7a5f8cb8d06e2161416a4bef8f9206c440e412382f6048c24941a582f611f40d241fb8a3607ea5f6c0d1045a01ec12f4bbf977e2fb234ec2ff0d3a18d6349863497db2fb43dc81ab0f892fb60d881bd0fe5073e5f681b7039e06e43e041b797da1f140db87da97db06c40e581c91069069606881a4832705e40c943cb8796073c0e581c50f69070e5f681c9036e070c3d74bed97da1ed40d587c097db06c40de87ee815b05fc0bc80ac97d71d9c3b281af0edd2fa61d283c097cf004c2714be58a2e15425f1c27d0aa12f860ea851709c52f7e28b805703ed0446029811097bb1a5c2f146518ca21a542f04bdb8022005c0674bd984560a1a2c1c4e30b6a160c2494bd7879a0f725eac6950ca12f4e5e98bd515e207f45734bd5842a082456f4bd395c22bf41018aea954b120c248842c82d3058c0b0816915492f464b3894102c6057446d805512a12f3e49888bb02ba22e2498c16302c224c25e6c3cd09d20f725e5c1a3076a0ec406a40b589760ed42e140b18162001c05a4bc982ea0e640a1819a978f05d41ce80c10339068e0bd81a2978b16cc1d485c2978712cc0ba81b1028a06642378bc18bb218425dfc1cb038a06e43d74bbd913e172445943cb87961ee40e187da879706f40e488068793074c01984f905d6079a1aac3cb06aa0f222eac0030baa174a2ccc5b30b3217042428586971f0ac45c74bbb8d0218063498600977307540fb4bb383aa2eca5dbc27b176b075428e81f697670c3c0fc4bb1875e16fa5d7c1d50a2207da5d6c03f02752eae08e8158975316cc2e24ba783aa07ca5cec3d503a6010401045d78bae1a32496c92f125a124a08fc11f06e101fe0bf807e84f309e413983708c1b2e743064ba58bb6184a5d1c5b303f6145c28d85c49743146c0fc4b9f83aa07ea5cec69b0cf90fa61eb83e897370f5c28e83e896f305e45bc4b99870a0f1a2f4c68f0bd1198634d8660972f1a5c32446858a3a07e2338c67d0cd31a6c33446638bea19fa2edc5db0cc5186e34c861a8cdb1a1433845d98bb219b25bcc4a3070a064a5bbc4a316ed13162628b790c8d16fe2d985be972b05ec0bf80ce9727149c29a4b91898e13242a64b8f87060f02052c0a503252e360eb81d906e12e2e115825c8aa70e442a946078bb617cc07b45f58d32181a2eec5dd0be92e2606581a48247048c0d1462d8d3218b25bec45d08dd1a1e165862b84560e1c1b8447188e22df22aac193031e0e2409d4553858e0bfa06ac55309a21552069c0d3001e03522efc5df0c5517462e8868709891a7e137869f0c4f1a2c31346238d36188a5c3c11d00412e160bd81a4970719045c0c69b0c191856342861496ff0d5c18e4b7d88ea110a5bdc38107812de634a868696ef05e4054838b03252dd60b98083031203dc2f7c6070d3217ba0c8c1790321) (ReplayFast.packedGroup 6 0x78408b84c7000a2ee23d8c5e70c250a361d5814b05191a6e3b480c10ecd1a5601981a68d23016c5c34677876a12ec0f9462f88c619da13cc05d0c5d01160228b5304f2297c348820b16c11a462d68b6f008a2d4c13c820f14bd09fe01e827e808b1a445b787b904f2297c022821d16b11a4e00281e28d23011434d41a589f601040d243f58a5607d2022c04504fa145c609804504fa145c5dc800503ce09e452f8a1f143a0fd45b7822304362d845a1830b060e1a4a1fac27914be011450f8a1d0b5a2d8410b8b43034e078c125824505960dc41d780d484ff13c4057c2e903c501165b8827f008a2dbc13c8a5f015e2d6410e87b8815f01145b7827914be1ef40288a9f087e0fd45b3404580460014003827914be083c110821b16a62d645a18041007a00e45b18ab914e601145b38437087e2dac54f827b02060342022c4e904f2297c10d8b4304422d641118b61041e2d4c50f8a1d0f62162c28e8a9f15ba02bc02280db02be092c172806f03c2178c27c8b970d2a2dca13fcb7104f2297c50f8a1d04fe2d9c3488a9f07ea2dbc10782230442086c5a98b6116b22d0c032851d015e092c172811687eb10ec1fa469184f2297c3d88b6f0d222d6402887bd96a6082c3dcc5ad16c11ec602f827914be083c1108b53176e2d6213fc27914be287c50e843716d610fc54f827f16de083c111822104362d4c5b08b591686017413d8ba717720c1c18584c70d27078c0d382e5077b09141b8427f84f2297c50f8a1d0d222d64081805116a608041058b4316c213c40f181a70496091416f837104fe0ef4160469184f2297c50f8a1d040e084c5a98b4300ba1a42328c65100dd09e613c8b590816103c349469b8af62d6234cc03309f2078a34bc4f1034d0fd61fa8b6a8d272dbc2be8b6a8d2314442788c091772078c1ef81a68d1f13ec0f1468d89f6069a23fc24d034d10d6019811684f309e41fd8b6684f3102c5b5827908722a7a13cc10100a601d413c8b530202014c00380331686080c5b783fd081a2d9c5b5843701a20a045b842798202014c13c442f885e11fc21a4593823a164c5fe462f850a18ba345c4150a65134626885328d130e9c1e3465f881e197a33ac3af06e1197e33a83fb0cbd1a1e1d283c48d0b14541f4467b876a19e625d8b848c8b00ac322467789da1a1233aca950af2000a32fc003087215e4598465d870a064232cc3a70169195e02b86308c9b12ec05f449392ea25dc24946498afa15ac59f464588322f3231fc5a10b4e07e4271463d8122008231dc439086e2a5a318c27d0c5f145c5dc46198fb61f140d687b88c2f0dfc5ba4597809e165a2fdc1d517451656017859489cb014c2724323879e0c8a0c3c173030d06760ba819c814b128c052418982e606220c1c173030506160b981848aa70ca42a9419b82ea066a0ccc17503310f9e1e783e68bf30ec45c445bb8b6216ea2fbc6450c2d179631f85e48be71a2c32f45e78d1617ca2e9c6930c5d1716349861888c31a6423043e58d320f9208dc6990235170e34c865c8b0f1a6c2c345c18d3618c22c4c6970bcd11ee33c847a8b0f19d423d44618cee11ea1a9c63d06a50f9631d8352823717dc08d430d83a60c321ecc1d517bd0c5e25b8bc685ab0e945c7423180c22eca092c17d024907e62da858683eb075c11841f38b6617020f4c5b30b85079e0ea81f4831b05e40c6418f82f2063a0cac179032907960e981e883c7074c0f341e183a6078a0d3c1d303c906961ea83e48343076416a419f87b2118208bc1d303c102fe0bd81a6816b05ec0d0405180ba306a026c5b3016900fe1b383610639000e2c48b2f007e014458d804d1526000c08b8055017e067c08081f316420c3c10f8b26833f1624597803f00a22c6c001811700aa07e40268a93017e25e44bd8075000e0024018802f02b205545588a71061e0c5c0cf8b2715ca087c0b281811642139c13d8517166e06942e2818f0f7a150c3d841f7804213540fb41f383aa055c06481f28b2b041403a4593818a00822c4c3fb0005139e02b81d504f607da08bc11700062b2402783fb165d1396080807485cf04dc00b80aa822f000c1fd803f807e02fc5978003022e2ac42028b2d0b4a16ac59d82e716710f7e1d58686807f0f7c01f8b268983145c2a643df9636075400180bf0af615845908b3704fa2f7a18cc0570a11045e08b8b2e82970c1c1b84117800600c408b8b1b007e2c9c0a58ac900aa04745d5833d0275045e00180570062130459080750202045a176c101019d052e05f8501079e16942d58b3b16721604234814b06450b9e2c084e7079e00b423183df0c9a19ec346858885c3056400b80d0822f045c549427984f601d412ac00701a107e60ea83191741045e0ea8255087e07dc28b8b36807f083405f4003817e28fc1118b270006012c2ca8b2e8007130459080bf147e083c58d81d50006019428e81f704fa1392001c0bf147e2cbc1078b1b03aa088c59384c1164217e451f8ac90d1e02fc5648003156228fc1118b27007e0bb459c8011165e14041e7820f16361304590897b12f2045c5d682e105ce09e40a68b3b064611a42c086590cf61a442c987e4829b0754188851b03e9045e05f851f082100fe5648a3f0d1e00fa057c1d503f207dc1838278807f28fc05f8223164e000c5588b2f079e083c58d85091676)) (q (ReplayFast.packedGroup 6 0x43e07a817f02fa2e742488483085a030c011810f11de103c10488fe821f05fc0be81d3006600845ce810f131208dc10485ad13b108de10289bc821f05e40bd84190dda1c2c36781a912b20824207896681eb264447d80c3004605f40bc817f041207f410289f70006270c0e98b9d006609fc1e4802113aa24f450184630dde06044b140c3818613d446b8023046e03d4087821d0b5a270a1f1c3e311ed13d62bf802287c710dc482413f886e2782087c8db02fa05fc109897d173a104207ac0c3046e008c32889f701ea15ac50640f58046030c11b865111b603d44fb88ff02fe05f41eb813f03aa0084248817909060f8c21689d90832084c4be803d128209e40878b890ef50f8e000852702fe05f41eb813f03aa00841b5835b09ea2e7412c83e30a6d194606180010ca213bc293849109060fbc21685328ca3008c061857f0ad227fa2d4c5ad119507e62778369091a149c27185a90b4607e231fc56b13a904fe1fc8237004604fc46d40c3846e102401180c30ad228322f5c17d02f200f417481368b2f0a244764501842608744b942618ad2238a061c0010a4e030c2138260898718a42a642618002030c11b802311b6149c1038213043a26544be89c703aa145c27b871f170e003427140c3800208dc011836b06b60964280863f11fe05fc0be8b9d13b2030c28b813f840e2652061c3f313ce012c1e680eb004a149c3288a13040e08744ca89c704f22ee46048231124a098417a895100ee0c8c32986550cb617ac2f2854d018601bc2dc813f0b2e130c2ea46518b4a191610e89c68c7f1684000852709160d8c0f9858b8a161532280c2370812236a07ac0f501d623ea1f3c1f30a9908de2bd8022811705f40bc803d0271013e2938be0808f080c4b84023846e26bc479817b0c7e011c4d385010046231c01a8033134625c410c82030816267c4c189ab063219145bd89bb0c8e25345ea804f08d20f9a011c21b0446083c4b8899f130600f428489371376012c011817b01162dec4a6832302be1942023c63f004608dc4d788f307f6231c10d804712e200f449b404782fa05fc10d8223041e25c44cf8983173a162c02389a3129a057c1f989ab0c8a03b45ee40478096012402389a71306162c4a6463f82fa05fc3c48021099a18fc11b89af0816231c20082230436083c4cf897113062eb40f14789846e26bc0e9897103aa080c4c1463f935608dc2bc89ae846f23cc248817d090605fc11b863f00420f544d18409135610b420c840f118e03b408a86aa8c7f00040e9835b06d6096426e842789de14d2200c17d02fe109a11bc00b001a000420489ab07f2269c11b850b086e26da11bc4ef06d2123421b89b70a4e18fa000c401046e00044d18041006a25c4463821b042e26bc1edc5ad133d000611b88f313661004275841d07b608ec4b8803d126e00cc463802317ae192c32785e90bca2e8c000808b81d2256a000c06f00021e240454ba3807a24dc01988c702c6256a1edc48309220f6c219823711e626cc20e835b06d6097442947898302256a11bc40106b60dac12e8491090615d44818ba3086627745d988df006608dc03980f1081627ea078c0f108321e225d9c57506b60dac12e8bb30af628225d9c21312fe13c4103821d03c226644e58511175b0cf46044ba3808200d411c897e974301dc06f808c971f084410a88cb0b5a236a5c3c369091a14245c34b898302259a5c3cb6f03f12dee1878c0c8473084c46f41f783aa07da11bc239046e240a11cc235047225fa476c17f02f6035a200c35b06d60974248817d090605fc47689b311e62dec4b88b87086210042194b8792e208ec0be817f0e3a106c20e89ab134610061ea802103aa260c2008201118d2dee1ad836b04ba1c7e0be817f034e074c26680208e3b05f40bf871d0e3e0082203cb73080e2dd65ba81fd0426230a5bac96f040e23025b9cb73042a08244b74b7392fa07f44ca48ed8aea0d6c1b5825d11da05f40bf899916e600840e98b7496e70d6c1b5825d11da26645b98b7583fa25fa5b9c4cd034d23b6248817d090605fc0ea802107aa13342198575120623b40d3897e91db0f544ee82350e3e10644fd82151412084c20688de846f08dc4764b71828a06625b7c2eb03c12c6e04481888be7112424c8089031217cc58d46438c6a190a5b5c49b15252c6e24c8b1a96cf0a8403680fa96c7126c0e28b6284870eb40a880b4847f090c1a4823e96c70dfc04181888ef32d8c3bc81af0f052d8e0e281b90fdd1af635e81bb0da92d865218b3d041e2c7a0f2c4f903c92d66050818e8d3f151c34f85ba8a37146c0f34b53845207b41354b4587520f125a1c3a5056a0f0259fc4f7034d2cee06085df84de177c2214b39851e0f1a59bc38107892cd630a826e96670e94598c34107892cbe27b81e08c5316740f946158c2a18a2596c38515292c9e0508b78964308a414a82409637104c20f4ae5856e0f1a56ec6350c212b2628b81e6957308045a24ab189ee078a51fc383056228fa17ec1ed05f92a7e2098442952f0e8c19f83c086a70b1c0f683530c4e09aa54ac3a3067e0f12549c12b030d29ce1d483c694e30d041aa4a5f856a28fe1d283c68ccb14440f345df8bbe19922f9c5f30c151a8633686a0943f027c0c9497b87460cec5bd4979807a045a4bbc33f06a91ef627881e08f73) (ReplayFast.packedGroup 6 0x5f40bf80f482330adc29c8405154904460be817f09b61374010404980461394205805900ae017c20781110166046421c8049131904664928203122504462458491090612340018597092503be4ac820312cd02ce4c8820313ed008e02f802300ae16b4023402380be102c03a802301fa02cc2078046816710041b5817d09160d8c0bf81d50a122ee4010828b09b60f9a023cb73135e011c4c1405f88160dac1b1817b09ee078c01281a705d2095c06f80c300a6015c14385ad016603bc34d81f900be057449b40ef8222030a059c2351229023e289855080bf07e45e8815d041224d2024c9e7040625d201dc941040624ca012c24f167d000600089fb007600944bf800113f610243294025800227ec01284091411009600089fb004a00ee20588de804b00044fd802507e627aa012c51f0c92088411189b3139617ac4a28025142e10fc1028928804b00944ee86310a2e09f403081e7029a254c17a80450232057c1af402580020ffc4fd4001804a24a432d800107e2237c01d80250645000601289290cb601242238483092210ac000890300be023c01d88de811f0dac1ad817902fe00bc082825b016500ee024803b12fd017e2238483092210ac024897f0002240c056802f11be00ee10d83f914110096024897f0002240c2238491090605fc0bd803b136603fc012805f011e0334215827b015a2664017820111bd009601d89b30002240c07f817b004a02c614080d2804b00944f5408f8002240c01d89b301fe05fc0bd805f019a0a0450b83ef0ac6282201dc04912fe0004481844706d60d6c147825b007603f411c403b892205e4241817f016202ac01d842a809300044818447092205f40bc848302fe00e40248999011e2e7421580ad016609344d980ef01fa081c46f40ef8002240c0bf803902fa023c0e9802107ae0c8a047c2ed13d6023c0008903007205e40bf80ef136603fc12680aa81df03bc201857d141103be17580ef12a50bae17689eb00b6023a077c001120600e42238483092210ac05680d913ba0bb44f58043009210e449480fd11be03bc20884f105d6078a176c05911be01244cc80011206111c176824d040e26ca024c04900ba0194191c65b12510bae014827f05d6251450d815f17ba18ba176c039092205e4241817f01661a3421540498002240c01c81d302fa05fc01083d713d60124047c43912510126000890302fe00e40be81d300420f5c4f58279004b10dc50b40018102101c494802500022662012c2ed11be01240f58651004a03b42038929041619244e5827f128a023c02f805b13d6254c0af806f0bc22f5419185a31439023e328827f128a13c417688df004a03b40be817f173a277420c89690302058c03785e3172e1624317808f143608cc5b7465185da237c4bf86510ca7086c504400180ba0004102c27b040919464bf82ed11be101c494821313660144100899885db101c494808102fe05ec02982ed0001101e0be817f080e237c3298999087227ac1eb805907fa282432a802103a6194232ac0330ca1194e20388df0102015c00086570ca5101e0408655080e030c032865a880f1954329827d080e196e21c89ea8cab266410586490b5a272a329c43b142d1946101897e8c9326641078a08840b05fc0bd805d01ad043e0bc817b040a05e40bd810e8c7f1e140d4877c89870f8c130442782fa05fc039802102f205ec21386e90d7207343784427884e1b2c0d48704884f06fc35e440780ca2ed21f1c43b087227ba1dcc98104362832130c4910916120c2468921125a10dc48e4235924a08244894205840a1dcc0dd877c840b071c0d6878483f3256c4b3820912b104fe1b1836906861694192410b8216260c11089948217081c10789ae81df266410589ca81cb030c00288c701ca22dc02e80ef06b60dac085825d0d2e2dd2085c8c704c203bc06180e5116e017446188c7040a232c079c013002a142c0fc40ef918e15ec46d40e58186039403088bb016e22d446380df06b605e41b1817b021622f40cb8773171e060446088b90bd60f0446583b90f05039605b88c706d60d8c461828704c6037c0bc817b021622f43ba878103521da206fc0df0186039447980e901ba231c029891481cb03cc07780e5116a014c47440df8186256c47580df01d6243402988bc821f1de43cc40f5899a133c01040f1930210fc48840c38046102c061402381ea008c28b80010a4e122c1b184c31811008e203802301e227fc2b289f681e3030c07a81d5021e00040be817f01e213dc01981e30802008460483d712f608d409f841907c504fe1eb813e846b0f5c2488483085a05e40bd86ed0e161cf40d6823681e3008c06180f5080e08d4248848303aa043c216800106d60d6c12c84270ca203c431f89e0827f04fc4e8442782fa05fc01084cd09b614da11ac23309ea08d421344f580661c7a11ac651046a1922213c8fb046a000a203c40f018508de4b18961086e25aa087c17d02fe0f5401a802081eb008c07a810f018612442458483091a2dcc1fe898d03fa124a07ac0f5084e08dc1b5842709220d6c087825901ea030c0118483080e10b427a84190ca6165c11a80f180e603c2329c71d046a165e21c8910884f043c011859716e60004293835b06d6043c12c84268b2f0dac1b185968ca315f447f44f58872246211bc43911d1))) (q (q (ReplayFast.packedGroup 6 0x6743d880f881d312cc0a2819a81cb0a9c30b40df8946064a061c085031102ce1da864c815b0c0c1a58300811701545d5405f8a2a153202cc1a9036a1df2023c4230a65010e00a8be6806b071c0dd87ae804f06bc3da4023800200d402380230216017c02480c300ca011c011805f09ee01240618005034e08cc02c81e305d2042c02e80610086037c0568221128223fc4a88925004e057c03b89e709ee10fc0458a0c815b011c011810b00be0124061805d09ee00140d3823300b2078c17480610086037c4d38915126e23cc4a68077087e009c0af89b7011701bc29385e30b121a2c046405f80be26bc10d897080bf0884109897c8047011c01180e5118e236c02482151181016602c82230442267a02cc645135d011e02380490186001427781e30b5a0d6c1b485a701160bc2024c0390221011e0118047118e230401182110b51011e02389710b5a1402023c21704260f6a012c041004900d60008491008e120c02f8059008e008c0568205006a235c45b88cb0092236c1fc843911a500d6023802300b202b410280350272245c4e183f9087226fa01ac0470046016405682050922122c241848d042e00d400183f9092603c431d40ad81d2230446181ff119501660238023015a16b402c40ad8922120c02fc025049e00e4020805e80b3016410280b30c6202b41dc80f3087603d2059c05900ca02cc46b88d3087222da059c0f3016610e407ac003043627da056c8d7116e10ec471405981ea016446d4047808e02b4087840908b204fc07a8153098e2ee4159853882a7043c20480ad027e03d4023845902a60acc2688bb882a7011c22c8538827f011c22c824f0a7104662eb82f6821f02b40238005004a040c20483f301ea02cc07883b9087e03ce492821b122103c628b827d182902ce4f3821b12e902b60238103004622dc20488db07e6116446980b31182080c46180f104fa02b2078c02311a610fc4718517182902ce01184f7049e306405640478046011c45e8047016613dc012824f007a0784161834106b60da417885a712ba088c4b340b3808e102405940e981d2085c105896e81d3261c10089728167255c10d8966808f05ec20480f3023202cc002805d00c2011c01280e9021e086c48880f11291043e074817b124a2544078c161032e1d9a059c11901e60fcc20481650c6202cc078821b021d04e64e3821b12e500d6111803481d3038c07488e881670d6c1b1824f016604fa08cc0f3081203d4012824f058605fc00280b281eb03d44ca820112f903d6107821b12dd02ce12782c309ee0784012803d02fa05ec19d8153126202ca079c3ff0812008c0be817902f6236c46780f31186083410188cb118213dc012824f0bd62dbc01c800503c20b0c45c88e7116a0cec0c0846302a62f3c3db40f3804605f40bc817b01e6001402e8061008e22dc45d88b5032e03743b98181027222e2079c3f311a6059431888b7015b10fc47140599186080c46040498432088c460403591b6085c4be4023823203d401a80230092016420780ac80930fec07a81190092008c079417f86b60d8c1e2416582fe05ec13d80cc821f24944f3843f141903c6248848b09061234078849281e7195c02b81d502f205ec205820501e606ac5df817d02fe043c010803101660594261893c821f05e40bd86a90d4e06bc35840f380ae070c079810e838705e40bd81c2823303d401181190cae27341fd89bf03e210dc4e141f183f20fec4df8657139a04240f882c083f30fec0d58657139a26fc0fc81f184f607c20fcc0570cae27340bf817b019a07c621f89168357015c1ad8b4300e610045dc413f878a0b0a08cc02301ea00d402c840f138d044627b8257034d03d6024836300460d6c1e080f502f605e40e18071021d03d6024836300460d6c1e080c3005e01d4079c179084e03cc07a81ad03761bd207ac6eb035e1d0a079c17902f61c2436f81c70e2101262078048815b25f40ff899480b3016410c820d12dd01664b98203130d0126011895d12ce086410f8957006a256a023c425015900ee37881ab0e1d008e011803b008e014c02b805900aa252c4a6890b129e082402440478076008c061802f080203cc2078047046225244a6821512a103ce12b84f48077008c0be817b006a00ec4a480ef80aa055201dc03b0046014c02b805900aa242c4a5894f040601264a880f3087e255201dc0230b5a05f40bd815512a2080c4a5865712aa2e6c4a78049174e09ec01d40498cae25544a7804909ce00ea024c94f12aa05fc0bd840103e201cc066803b887e242a01ac0330049008e0118049006a149c20589630ace25aa01ac0230076124401a8483005e102c02fc42d0a710126002803100e602cc0ae83fb081624e45ca893d0872242201dc023000a00c4019804900be03d451f8bb901de02cc0ae8935081e00ea077c957081e03ba07ac00501ea0fec2058961172a258c21c890c81eb05e40bd81c3021d02ce0bd8179177e2faa02fc4c7004600bc01a853308162a92024c023000a00bc06180350922120c08482b7056610b402484c70a65012601180310066001409e835b06d22ee429984f305e604fa011c4910906102c02f802309ca01242ca807502220464202842d01ea14dc1598401177202cc1fd840100ea3054213823681670f5c60a826107c6103c059800281eb) (ReplayFast.packedGroup 6 0x1842197c32f10e60cdc3eb432f86660cac3e942af855e21cc19a888a855f0cac197887883f30024008807482a7194c582410f81761c4207bc10f055e03640fc817b0eb21d7442b82a708a2054c5de804d097619ec29f8281016e2bec22d83b90d36205c23880f68b2f19ec1d8863b078d054e1a0815287e30ec41f84153821e07e4343889f0b9222cc25d81530d0e227c3f482af10ae03641af8339146200bc03a8a6900621a6c1c485968c770a0402643f18c3e032c02a80b483f318ec44f883f072a0abc42b82a503f2184c2f3835f07e118ee0878381074a1b3c41f82af112a0d7c33c863a8d9f0cec1e245e38bc6222c19987da8d0f043c1c086868d7b0aa4150884e8d4f180430844718bda185c33084708cf30a8442b462995ba0bea2ddc4f70a69130e2c885ba857302ec22884c305710c060a8814f004109be1378061050d0ae61cc8256853b16d4180426f85160a1c28b8c08821f043c19e829d055e036415c82af0cf209ba2d4ca35145a080c515426f86be159c13743f5800e01d203ec07d07e90d7e03687e8861b01b43e442bf80da1f5a14ec341021d07c630880a58c0205b204bc38902f2128c0528097061a07c2087c6bd055e1a9c14e80d9057e0bc417b835f0d4e1af4157829d01b20afc178804d0a7e043a178c0d905e10c0e1d78628821f0c0c3f485a9021d0d7e353889e80c7018c0ac429d86be0a74431469f84520f0225ac4b50d3d05ae308860102d50a7614e8293109d1b2e25786610cd211e6221846f88f211ba35ec6a717791ac61d38b84878315141e046a781b20abc15e83548d37215c04188168d1b291c51c821914951a2e2f98a3115da083c582467985320a8442246038a16180a2f7c5ef01f5195624f86548ca319445918ab914a11946328820f04362c5a32dc39901e1195609681868ca7080c57646519476080c522464d89aa136c2a6464981b629a22a7c5170a9d191604281848c770e6412b86130bce0fc605d83f084f7015413d462f8346016c5c2461f80ea00bc018818c84cf2bac542826715fd00be01780748c17181c466821f11b9181e46489a1044626c2301c50d175103d61c382df049a0ba407a45fd8bce180a2fdc05317e917e62fc821704162b7a2fcca2d03fe28aa2f9c5f3041a082c51a45f395e2088c51642e385c60dc22f0c5c10c09175e60a8bec8a37086456f450183da0ccc52344018596167418e42f580aa0562157c2af113e0d04157889f070e0bd41d183c485eb0abc44f8355080220fc44a8399055e227c1c3828f056221ac2b382f5168a22ca17ac0b905ea150c2808612891b2b2428d85be88030abc44f838717f10abe1db82ae86cf17042fe42cf87660b3a17bc59d0ced0b8625c8bc8855f0abc1708bbd0fd216cc19e82f707660c1403684510bae0d8c41f80bb096e03c217bcbbd01b20b0417b42e1977a16cc17083b3060a0d9c1ef859d091607ca1b3c7e907660ce42f08af70be616fc584828104fa055c5438aed15820be41b342e185c20b2c1d7859d180607cc18e848b0a2e1002170c7e906720364170848c8be71fa46038ac1112a17ae0a1883e8bc70ce419787d68bc30ecc2ebc4bb02a605640d1405d89760ed402e45a9866222522b3c56711290b3e2a58549059d165e0408087032a128c453459588a2095c05d84c28b1302ec0724407880e0eea10ac5b3116507e612b883e821f215c10a81f9021d123606c848c842b21ac10a88568acf07b4435453783b20f6a284c45115f508be2db822f06e10bd625c82f48a03189c13843bd81520ef227ac58f0ced139e1da80b70cf1130e303861289270e740ce430582fa0b34315426984d20d44182423581720e7411a44918c3e182a246c0d305da2a1a08cc5810231120e0308bb888ff2e1403e80d0826704cc09a8020884f11f40ca442387260e54410405d8bf6017433c44078c822e0418b421584520852108c531042110061c385b305960ebc1b8822f0aa10fe633b859d05c10fc622880f887df1f940a487c48247068c091815887cf1f5c448814510590f8e05d881c8233046401643e188660ffc21843db859a0082167c3870c562e3416784e287830c5c1ce8b34877b128c0ca43b989460e24052819102a6025c186c13300410a26144830d05150e46587800304062bba1b4ca831502080c5454367817620b21b1c395072220b21afc29d054a2112191c0390d2d0c0e1c98302861b0174604405795022a2c10d82031442015c54143038722217a180c2cf06e10bde17082f085eb02e40ce42f181a62a14176c0bd01762082068c1a3170a016c06842eb97060eea16fc38705be0ef2170c4bb076a068c5c2805b05c1005e00b815884f7014c059426f945e2bac02bc057174d09861a8826a84af02ec25b819c811f19dc047804c84730b7c1b8423789760ed45d4423589660672118c03908fd085605e826e84270524259819a84230f8427e420586ce097a0fcc6230c8107c61c48190838f021c5b341c386fe17ca04bc007012d06ae1d38ae4832f129c5be4059836201620c4c1c116d506062598b7082ef0df4549411b82ee046a0bfc37f022100b6016862e82cb0e2c50f40a582f202920a9c17b0bf104fe020868c82730104186411189422c6a087c377054a0eea061c4a10185042e1c38179013e0f7c07ac481032903ce2ce831e81e3)) (q (ReplayFast.packedGroup 6 0xe2c115837105a2064c0c880a30275038e05880ef039e02c415680ef04ae02c415680d905861fa403680e3145e10d457040e781620ab4077825681c702c4077823f0606129418681dd110d02c602b823f070a0ea4598823f0752015c1c283c705ce08fc1d48057070a03bc0bc80d90162038c1588b7705060bb4246845108b62a641af81ed0779038e06c823f00ae05e4077838507520b9c058827501b2055c07a82f503622fbc0ee8a7701ba038c0738a61144e000c0ad8425081a2b342b68aca85eb29d417a8aba84eb15544bc818c816316cc06980b104ea2f6c5f885be85cf0cfc17342f585ea07741f1431589de13cc2d740f581ea0f9a17ac0bb104d0b9e11f8057070a2d12066c6f5019a138a15fc1bd06e10a0e06c80d305da03645bb870481eb17ac1f740ef847e0ed417b85b300ae12ec0778509055a068c317817901b20abc0fc8121023a03d41c4828306e218ac23f40f58bc60d0c5278af71566058c3f440ef847e036407a80ee855f0bdc0ac41bd862a161207ac23f0cee013428983b50976015c0bc80d9070a2fe433d862f0c86029c1e580f50bad029e33b838517f20ed425d81a3062618bc33d804d02f216cc2c2837100fa0f745d5818c80af06f4156805705ea08fc05383b305e1029e15f82ad00ae0bd4173823f014e0abc58085bf05e208ac2a5825701b20ab417880f70fd201b45178369050e014c1fa80ce86d30c3c0f78abf07d201d457c803108d22a9c441812b10250abe2d280a7855a03dc11f80d915ee0abc2ce8c0306520da41f08ae109e2078c0038005014e00cc0678a67145e036c54243e1855a03dc0ff8aeb04f22a143438335110d0da657b85af15fa088c10c8a2f0d322b8217cc5a317a50bd611f82bf0cee0bdc07b82af055a015c2d28af6857f015c173823f04230ea434741f983f20bd2087c03300e90336021801b019903be32182c080af0a3c11f80d900ae0b04321825701b2015c160823f07660afc2df854b0a9209f40f9848b090e11f432182e7045616cc17c80ef04960934127837105a6043c2788210821f03641f0845b08a22c442b68b0e81df08fc06c805705820ecc32182bf0b7e09f417c854b0a920a04077810f05a6166217cc1d9003a004c0aa8324821f0b9c0878523042103be2d580ee84231d74271410f85f20da4108810f09c50be606c845b08a20e42077c23f01b2015c16083b3051e0b9c15f86770b7e09f414085490a96095c11f867701ee0c7419081d905a60b4407782f9049a17bc2f984f109c600340f145ef950e192451842f98bf22bb4571820101de28c215fc23f01b2015c160828f0b3a190c12bc0f7110e095c44f4057851e0b9c11f80d907520ac430e85ef067e12340ab8057049e16940f984a505da034c53a8a8d15062a3c17c882d10be0afc2b9839d01e1015e30e85ef067e0b9c15880d905da034c2d680568c4306841b8461d847e0b9c15880d907f117be11f82e707062d12186c6bd109e207422883e3061a0e5407845dd87320cac163863a8b8b02ec5484585824216140d043cb8c860af2173c2e7076e0f2c07b87e910ae1a6c112888685cf227c1738bbf01ee221c5df88570d3608943f442e7837a08fc1d484bb034618bc33d804d0cee03dc13c82e70c860d5418985a302b22f4c004811685cf08fc33d804d04f20ab41d484bb034619dc06c82bd06aa2bac1898566847f22cc5de823f05ce130a0d8c82703621f4a261c7e9036220fa1dec82103621f321afc82d03621f5a173c23f037a0e145fc82e70682221a173c23f037a0e145fc8327067e1fa444a82c70a820b9a0dec7e9037a205a1a8c38b077908fe11f88b2844b0774156806d066e089211fc0f7110e08fc5de432f87360d4211fc23f07060cbc54b84c30a1220fc44a832b0fd20d7c138812f1155130e11f8383102e0cbc54b82ad070603dc3f4835f025617141158451098602045c5825909ee078c019803d1445130e2f784c28b8b225419582c710d6150c173432f847e0e0c158886b152a150c44a82c706561fa4173c69d115d08fe2e480f7110e0b9c5de82ad165a08fc42b4271873612e40a1816a847f03dc3f4835f03ba0cbc1128081010e2de4453416b82d6066a112c271047e187431085c50bba08942bc8b6684e315b42b9822504e22d9a173c0f7110e0b9c40b88570d3622540ee82c706560df432942e781ee036444f869b067e205c3f4812b066e0b9a1a9c54304520d4a2c1c1950c5a1ba228cc5190b051a26114837b07c914261c2868886c7229c29788568653036422d850884af0dd41b1883f112a095c19482ea8e170964293870989ee14ca382c45108b62a2237ac01900260332376c32d05fd1bae1c18a948ba70df409585d302ed1ba609382dc8d3b0e6c1a88591028e1a72261c37d030604ac3f443518962130a0f5c351058a07aa367c5410a8a21b2347c383078d1a1e05d88348cf302ec0c04643809a0a0433d450f8a1e138a248c357063d0446590849102210296052860885cf29a4554803705cd0a0e0bd85b3076a12ec33d804d034618bc0ac812106e201f6141807c83d70c740f5826a8be313c40f142718b8a17c2136c271069a09b224fc6430775061e1be849f0262061a109c3990425194e3f4812b0ba6060a020c0410d1d174e30485d305b918ee0a484b305fe2b740cd44718ba6) (q (ReplayFast.packedGroup 6 0x1bc4fc807711fa09342b84077809608544fe82330b7601bc4fc84e90b6e0db41ae85b3010200ac20e857b04ba192c2a785e91326083c46c84e5124601dc04680dd12c903b62db85b301fa26b429d89fd0ab228042a78993041e083407640fd8442087c076c8d907922712037c215085613c430584f1009616ec10a85b70b6a074c4fe80ed1402141429280fd09c614342888a071326153447e8323049a26b410388d900de10fc491454d83a213ac1e7857b0c8e17442c085a7140903f6025821513fa03b450085bb09e210ac2d980fd046223f420e85410e9d03f6025821513fa03b4500855f135903b62db850b0bd5012e2db85b30096162c0258215085615a407e8a0b01da150e2bb89b081db16cc2cc80ec81fb012c07e861d042a10ac2b4856f1336083c47084e50ab503f610a842b0ad2012c1b6835d0b66153407e808104ba150c0198b91034d150e2b785428a9b16dc1b683650b66153406a8517050d03f613c80fd0bca2614110806f11891796107820900de232207ec8f5041223c2076c439124d01be02980fd021d012e21b82150b7610ac2b48a190c56283c02585771371012e2788569143213ac1188907005615ec32785e5081e239402580ed00de10e44978051133a082c4e7827f128e058c4b6462b886e085421585690ade286208cc2d7023116ee10a842b0b6e18ac4ed84f10b7618ac4ed821513ae16dc2d9855d0b16278a29dc5b709ee093c29d462b842a275c21b843913c6246c13c898b041e082446889a509cb00cc27245bb8a66277a2b8c5711359164e38489fc8af700ac2c945698b6e1c222adc4391255150e4708221136913b633884be8817072c25f42158ab610242b489db141e13b45058543136218744cb840b11ba16cc2bd820b139216ac50882150b9a1fb445688a100da118c1a087ad12860adc4bc457b8b92171c228889f08b20adc1b145438812276c2a184ed8b6e012427b85850a6616ec48089b1082a08cc01584ed17ae192c2bd85e9132e2e8413c892689db13b450885ab08160bf22bdc5851362081c20588dc8ad3156c2b4856d143216142bd89b88c3b16dc2d9854f84fa153a2b4c5b70b66153428b85690af615b4107840b11c2161446445698af626142c2856d1335156e2b0855a815f00f4057455b881215a42c2855b141515a62b489b08c3326e4103899c8c1716dc299442d891e12042c28471086510ae2478481085a01242154607977e016431f876e8be70db41ae811703c613dc12e43eb8a1e0faa09fc48f0902009409f84308a1f074c278850e8bdf15f44d445eb8b6615322f1c57d0ac626e2023c5b70afa15c446c804711c115262db85b30a91175e2d28a1487d7148c28a8a0f13620fac2b589f88b5f156c507450f8b6e16d41eb850e8b4700e412680ff17e5166614080d48b2710745eb45858b6e16122c6c5b700bf16cc02f4585849e16ea013c0270c3215d62ba81b30352201a2bac835037e1fca2a4c5150aad150e2ba8a0a8a4716dc2da81d307aa13ec27145138aca27c227ec385031913ce2d4821b041e2b7a261c12d014a1952255c0c10d3d0b3e2d982ce894b0ea40f9449382862f2419681f088ff0e1c315822f0aa104fe126813e88e30934191446995c62bb41008a3088a3015c3d4442583fe2922200c4011486295c0ff8a4c8803100410b820b163d10065958201169504c6098815a830b06141fac663097d03a60bb8c1101d10fbe1d985be878303041e043e783ce2e9c263869287c70cf420043e1894219121edc37907b50ef60d983bc86d70e145fc41ab870606aa0c4c37d03110d6e1b580230a5a0d6c12e405b80b6164a179c389026614dc17943dd87ba1b7c0e086be87bb06bc0da86ba87b70dfc42843cb895612b4253883c877b0e54074439b8172124a1b4c58d03be13f21afc41d14d9096e0e9825a86a7194411c89b11192083c4c242fd85fa181a194c38117d10c365178afd041e2baa17ec60b043a08844e4425b83ae096a17ac497113501665df8059177e1d9c0e0877280b301640d78764813b027401042f189ee1a52176c49b0932203a173c4990f41054e0a98ae285cb126c24b8810806b17d40bf4027806a009c01a87c103821fba01ac1cd0069009e0da802681c32a1c58180e114d10b86306819a84730b9411c42c18b660b2c33a428385060b84160820304361a32170c2830446083434642c1947a083c58c428385060b040ff82170d190b065a4820114a90a0e5948b1d04162902132c1ff15c1098e1c48179171a0f6c1b840df84ca098c57a40a18142037a138c39705f9073e0e78271036a07343c142718ece06ec3b64017894e11aa007c00f002d04460c38c1104250226044852f022109861d4838315c902fe0bd82bf017d095e30d823c847f0e6c151837b0b620d4a0dbc2b7173106c612e803d156102c60d482e10c26189c2a1829b03da098405841918546150c5a9415b83ba0a8c55640f78aaa10ba077c65f0219039e16381a90256039c058820104e1039e163837d035204ac170847105b902c61d081a9028602c2053c0a70a1102c631482e080af03bc0588057039e03da02bc0ef047e015c1d980b101ce036416082ad05e1039e07784c281c70b1c3444057816203bc0db80e700ae038c156815b16ee0ca20adc0b101b20b0411f859d180a16cc02b817901c6) (ReplayFast.packedGroup 6 0x612021c0c90cf5006e24d8118801b069c0cc83a900360ad4016819900360ad41aa85b303320ea400f801502aa07dc10e800d026e006c15a823109aa0c9c60480430d7e1b4c36486d10d8a044435d4043895203f402187370e061cd4394814506fa130a07ec6df0dce1b9409686ee8087010c254849b03c61bfc5e4844d01f9078e09582c70ba62a8c0fe8aa080370ea403781990752007c00a815503ee16cc11884db09aa15442df86db03d2122c5cf801b01ae133400684df0342078c13f821f05f20d5210fc383077e003426681e30b421a2c0a981090cbe0ccc10f427f89b6006c1e38371056e07d210ec4db003e137c00d821c8463136c00f84df00360f7410ec179070a2e6452f83c5056e0d040e8c1f50c41066635a85cd0e2e02ec3a4821d00360054067844d0e2e074400f815503ee09fc11886c9028a0662118c4ad04260524118427f8da61cdc0a1819883ef0ea42ce833f063e0d5c0fb4199895a0664118c6131702176c33e84bf081211d453e85610885087638b801b002a033c10e80bb089a0744544421f8e52077438c421d889a1c5c0e8801f002a1a940aa86ad028a2b0a10ac663009507de26d84d50b3a300c19f8a9717c60c820e8c1d10d7e072c35441d1837206d435241a78b9a1d220d2c48b07bd061615781a2806b00d433f4119838204620a5c49b038a185a09fc201000504b60978492823312fc331818881fb183425f40f3875e0cfc2ce8491152d03b61ce80e881d70ccc0ee82c70ba503760f68af280ef0e0403b40db89462d62046c2cb075e03ca03bc3a7166101be1a08b3680cf17e42344065875e0f8a02fc1c1025a0612025c1c5097d01265b48b6508722a72023c3a517b1010e0a181470e1900e63ae85c70ec500ce1d88b84805b0e041e3402b88362c32014c30b0295009601483ff005a00ac01289f8805b100c0144025804a00ac4e280290a46069409f89ad0aca280428b820d13250096015802909f60f542db85b500662f840168039140215644fe8565004a26b201cc3ff005100b60148523006614440164033805216b401983ff005200ac4c98405041e2362019c029005b00ac1ff89f8805700a42028049005200ac01680330072143c1f58025141500e6014852313da27a40128511011a26a2019c0290056012401989ed004a17ba019c3ed005100b6014802b0092148c47088d5004a143c28a85e311b900ae2238029006616dc01483d50b6a13ec0158be10a4614442f1802c805700a429184fb00562324023856b11ba142c472402b805615f42b586190052148c2858038805700a429180410056010c4d8402b8a1600aa024c447005200cc2b780290806150a021c06706da0dbc1b282fd04420d4a019c13f034900b621b8a0e805710dc4dc4029806600a428e806507d100a602180330a1e00b401580290ade26c401cc207132d00a602180330a1e00b401581d30072276c4cb802909d6105c0e88bd70c8e082c4e485ab1422017c507804b0a0e012202fc3d70b6e16d42d985151722138a025c9270876283a024c9db09d60f340248a0f0a4a17442c085d680930a042a440398072010e019850f0056111c2158043009200ca021c569141500ce019802b009615cc4f6402d806600b42878043135200ac223842b0aee15a44f64043805a00cc287802b088e10ac2db85b30a7627b42ae806e805b00ac019802d13d2012c2b789ec805b00b402180498092012c2db805f1431012e0158447085615a2024c5630055010e1fd88dc805b0fec01640398ade00aa016c02b0ade2372015c03300720124015802d009627a2016c50f081a2352015c049007200ac01985b70b6a074c03b89d313d20f3427584f1008609fc2d5893b13e600b4231864701b61d4c27140db89fe142c286851113e227d44c785250b0207442e840438a4200cc4e0802b03a616d42db84f109c6003434b801f0036010c01989d3043a082c4d4898f085a014411881f7123e23e4159841d01b61aaa03bc0390056143c024858d0b5d015602a8074809300e42b6802b80660fcc4e989ed0b0a26a403b89e90a26037446a82f10466012447c802b00ee27a42c289a90ad210545e6864b0bd22e8448f82790412263a06ec07713d216144d485b70b6615944f884c1011b081c4c740778b0a26a402488f909ee16dc2da85b303a6182c20688d501d6081c4c7851109c6116432686b70a8227c2037c58b13e1012e1fb88dc807316dc21585930066279428789f9011a012c4e2803313ca143c01c89f8809700cc4f2850f13f2012c4c980650ab228043188570809700cc4f2804b140a275c037850f13f216cc2ac80fc80df143c4fc850303a213a41e683d70b6e123c2da836f091212040e98519015e138c503893f0a2a160401684c51401012e01989e50a1e27e41eb85b70b6a074c27c84e30a2a023201cc21f044608344d688d90cae264a019c215085616ec025806f13f203b4502803313fa01dc06e88fd0072069c2b885b30b46248c21f80fd9722280206ec215085616ec025806f13f203b4502803300ee27f42db85b301ba25e417489c5041a087c4c989ad0ab2153c50040dd883a281449f8463114500ce02484f70a7626b4110821f041223644e2899300660c6405785f3140e046449f4077842a012c03789f913fa01dc046c559140101de025821513fa))))) (q (q (q (ReplayFast.packedGroup 6 0x171c3b0401782be1d6c00b81af03361c5200bc75b0b8e1d843aa823b0eb611340cc80b502be1d6c24d8017097e163c33e8209030906660cd80b502be1d6c24d873f0e0e090c0cc84bf0e6619f460182098cc20822121c44d0eb5066e0cd8754802f057c3ad849b07a60f3c2768016816b12a43ad40a1814202d2104c53f0411057e0af8754847717343ad4209879e0f44226844083d3031c062802083330f4c1e7819882bf057c36c41d5818e090a0e9c0ff152d057e3a8875b0b8e057a0ddc3a7002619720b4c077014d057e0af81688337013429f86770b1e0f4c1e783d1095e11ac33785db09ce11120b4c7610e2a1d6c24b83cd07a60f3c33b858f002e19ac3338465025e1cc403b85cd0e8d02b60f680ac82bf0f4c1e8817502d212cc0a2815f0ce617642fb81bb03360d3c23d8497093a1bcc3a0874b164e015c35741bb836a1d6a0ccc14904262f0423641698966057c5e083bc82bf0f4c1e7814508d9056e036833702e104ce188827d1751037e036816f0bfa03ea051c1770bc2028a015c02b01bd00de1c581928017002c01b404f8016013a088c00b02bd024e0058092801b002c00640d980160822067c00b0265028600581e8812f002c04b405b801605a201dc00b00b50086005802080470ecc1d781e6802711f40d1400b802600ec005838304b614b4011819901b1019e5b0802f805e2d3c1008a5a805f086c1018a4c80330e24050401381b200bc26e84d7099e004c0e9801900760ad415b85510a6a2f14026872308fa121c24580d703320e041df80670212041432f843103ba1cac37e815b0e49019e26784dd0a6a07540e980cf00cd037e0888a6a81b30aa43ac402b8112044401540cf88021c8c3ac80d90e26033c0d78745164e1bda067c75903761c4a066c387058100be017803b8e8a17343ac402f8eb20aa435984dd09ae133c27083a9005e0e0c158819901be1c9c0bc80cd0e2600ec05c82a2805f1acc3ac8457051e13742678013003214d439182c30e2606e4017873b0732033c0e98595017608ea161c17b033219ec1c280b702961bda154c5c70ebd0a8e486890f17190a2e0618b6310a509a62e587ac84cb00240028158824b0c3c183812484730a54255408d867a0232091c62f024502c61cb80b083d70d2c0f541fd872e09a20ecc02505bd075e1cf84b4833b009411c419983ae07642d983a906e106461c58198807700ec0e281b90db9056e060854508962a6a073c4ad1791037e0bd80de81c7169433b40df8b660ed45c6400b94e2002c1d380df074a1bec37c86fd0746038c38040df80160ea406f875e81c707540e9829103da077458b40df80160e9439380df0b6205d400583a3071e1cec39180e30e5d037e005838f0972039c307819d074a0ea426e84d703aa155c06f40e781ce16c400583a3071e07f40ba815b01c606420fec72d036a1b0a073c00b07460e3c07341918e4206d4360415b8e7206d436340e78c4a171c39081910e71038625681b90735002e1aa83c707020e140ea81d30b5a002c5e940d98a5e1d3200ec1ed159d002e00580d90dc5002e073801d001604dc0e980e10daa1bc4095815a81cf1b8439081c10d81038636b81c10ded036639681c10d8502ae27985a915e208045734055866e039a017c0d901c20154017833f0e360aa4151402f8016006416980ab005e257c0fe8265058500be0ea801303a600bc2fc426582f20a2a02ac2cf01c203640ea800b03b2074c00c82a105a602ac0bc826505860e8c1c2831b171a01542fc895e84cb09940fe42d383aa074c5318a6503fe29a2167c0d9067e0a84151c2c3059d08ee540823b1519038615180e085170e8c1c28b8c81c3038415082cf01c2036414581d50016004c0e982e8827f04fc577428b810e0364005801300ea0b4c1d183bf051601b445f88bd17190a2e040828b16f21b32169c0d90585038606c800b00260b4c17080e100ea1b0403688bf117a0b0c1d183bf17190b8606c81d50016004c0e982e105d301d423442e1875a05ec06c800b002601d4360806d117e2e341df82c285a70ab4167c1d515d6074c57081d517a608042078a2e83fb07540e98ae315da07f457b42a381b20754005801303a601d42fc426583aa074c1328aea81c3020406c81d50026074c00c815308d2103406780e085171ae404186c081470b1c376404f875608ac145817907160dc416882d3009e0254051802084ff112c54f426786ea0aac19a83ba84c70ab407d42318762032405a41f18b36152c1f7404f84560a1c5c5804f04b101ee0f8819a806f01ec01b800c844310bc09c8002843f1174253846c843b12b417084be801b00343484209801a0bca103c00d0a6d07de00682628267003409941e9801a0c0204bc00d012d05a600683b8813b0034167405b801a016a010c00d0041024e00680930139057e00680990c7905760ae8ac11462057c554415d82d228940ae8a28809f003427b804e83c7002460541c3861a070c51a820715e1070e11082091459037e05b80de834f11f406840f9855a01b407c40df81be099a0ccc09f04b106161d485be82ab0a8c5aa403983821952006c75d001a00e2096c1ed1579046617583bc8067032401941118832105c53740fd856229ca044cb0b06be2c42023c37f0111007e29781c2802b0ac4023400d801a0ed425d801f002a) (ReplayFast.packedGroup 6 0x6d40e583c7078a20ec1a0833f0f0e20a441781b7056a051c153881f04ae208a00ac0c31076005429c82a7165a055c06e882e802b12642538453097e1a0430086830bce19f433083a90b6606dc3c380f904c602dc41780150342208a06ec1471589030e24c84ad08a6030c0a284bf043a19f433f834d068a0e741cc8b810c360374596884d10c20904022879681bb0ea40db80dd0cf21e5a06ec3a9036e060405b85b3002a19e43c840c3870a0ea403a8b99036e0ad454a853910aa21a424688930a5e0372022c38514bd00d617e817e803f067424c8287003e22742538837008a114c25f8809006a2142022c19d050e007c44e85b3093212b40a28453043a20241ce839900362194446887b034a0c0a00fc1c70a72007c2538499008a0bf41794045803e1124022408d98060194178808c808b051425383a9093212fc10e867f068a0e741cc85f5008a030c0bf831b0f1a211c15a802c808b1fdc402852f0b3a300c022853f06b9071e0e382610c0d071e00f84a709321bac10481c705fa20a40c487f4838f129c24c81450892087425f839d07322014191815f10c1007e1d4826f038e205400f8854838f20ec03a826f09320adc375802d036230441af41b1895a2f2444940a5825602920cec3cb059e066c0a28211033a112412c81b5093212fc10e8683071e0e741d085e710de06c416182b5173106c60e3810a833b084412c819d08aa0b0c15b8b9906aa0d841a081b0833b096410882cf033605140da83cb093212fc10e8681073a0e84300886f033a0ac40af82c312ee09521e6c381152908460cd83cb059e05140da82590932112425f821d0cfe0e842fa881b02fe171c10843c9828e095a1dcc3a90b3a2a5419f849086bb05d425384990826112425f821d0cfa0d3c330835c8747051c2c88b7c84af08a4163837b03ba0b7c14882570c650e6e0f68ade803b0ccc00e438983ba0cdc55742f385e6207a1bfc46f083d0dbe25384bf00361a043c9887506db18041314287838206d43fa42118932210c40d8145089206d410e801b073a0e841cc8211112d05661c5809f06d902ce1da817b0b6608ac18282b301920f7c0598159050d08b605b826c819b08b4066800e824b0494088436d885219ec132803b03190b7e1cb82de86cb30140b2435f902a05dc442425580da098c12a8171066e21da12ac06d04c620c443b814504a90b7e19982de84c7051c1ad41bb810a098a0b8c17102de049c09e81ba86770e9c04f816509fa11f43178bab034506760ce833a84232224437821110b10d761ae844084df07040da87f084630324137823086bb119c2c3435b80da0ccc0b743538b8e22a21a5c5cd0fbd0cf642c85cb10a105b6196816c8323171c44b410b8b8e2162012c10b004a064219dc2b5045606c20cec09f03390ca62e3881a864719f433f8b810bea2f240bb8874863705dc0bf884a84230cec1084319900a1fdc22983970952104c2a281c2852b0a54114839d0826151459d43118f6607143b5430f835e1eea186c7bb038a1dc206bc22d01ad0c2e2e3886e86030d840d842fd88920fd20d8c385013e06440d884fc85f70ccc05642f987060adc54b42f382fe1fd2178c51709050bbe29787ca854f14bc40f40af871602ba120c2a7048104ce1d98132804b0bbc012425985c22ef2104c381041108461588328833b0b5411583a505620d6c1c1819c81630ccc058404b8936012a076c1a901d903a60d480e880b705e402d41d9895212fa09ac389026a06320e1c229052a177a087c10f038504fe1c183a9042207641e240af86a202a4057404f827e28ca00ac2b1002a07bc027419d833a0962087c10f17a5017e24d805e83ff000c0ff8a5304022d1a0ffc2170849054e0a981ff041a146a0ffcae703fe2bc2101c003040608640ff8b4c84072d6c1018b46817b02f40eb417d898e134208fc17d023d09761c1822b05620b54057c259015e097427b825885d31a2c1f38c00842b126c10a803885c717343cd42e18b9a171c4504025804a0b8a16fc1ed05f50b4e0e581b90f8d0b3e2e388428587171c3d642a98b8e1fb2134c26905510b062e3880a8553171c3ce41678022001409d40fb82ce03ea151c2d1064905b6097816c8483021c297824084ff15145ff427b80da095619b816e834312a405e854504fd022604481a084772bb43328b0483fb07b413681fd0a7e163c0c241f998222d8a078c24504960dc2044c4d309b2154411b4017802e1752015c02b011101d611d80750485037e163827080eb08ec078819b00ea1e9c3f38457039612a406f8885014e006c40a40df809a0bdc44983a7068200b41b582d5051e0a0440a885501660ccc041813d01bd01d6078819b02d221a417b8893097612942c787e7102a01d44428189065a0b1c30285c104e101d617b805d112621a43d387e7068201b4280827b03f201d412a80b284b7126c40a40f18f4e015c07882438b9a2272078c0f10477015c3d340f18f4e08ec078883b147e1e9c12d8385095a1f9c42a8457048617b45c08bc9152a224a12dca3f102a215424d84570b11090e5b381c701022de4452423b8372072c3e140f181e21e9a104c3a91661066e2e388b081e31f9c41d8869095a115c05c839d00da0a640784199896e15140608317174a09fa0acc06102b1057e15880b586820ca200bc75b002e)) (q (ReplayFast.packedGroup 6 0xac01082b306c62c1a010c02b0042054c15d8037175e1444241800503ce008c2f8859d063e0d5c1024037857600ac0108153006e0ebc2ce803f063a0c841ab825f03c617c201bc02b0fd20904010851f0ace08ea015c5ad00431fa40b1802b0fd2008412082b302a62c1c58280710ade2c0c084803705d101c6582868b021215bc581403d96ba295c1078b4a805700843f48343075e1674015803d0aea0e2c0b2818d08fa059c3188ba8807b00843f4834300560acc03880378b3a300c6028631006e004400281c3026e221c095856d155500ae01087e9068616740b8802b021200843f48343056602ac125824503b616741d782410b660c0c602848b006e0dc40e182c5114e12842e98886805700841a1859d056600f40c7803d00421fa41a1859d075e00ac2ba838b031a00c409d8bf7054500ae0388153005615cc1c8403d80421fa41a183af0566054c2d980730aea04341c5818d02ce035c12f811f007a04ea039c34300e6054c055802b808200ac453407180421fa41a1859d075e054c2d98071021205c40008a37162a083c10d8af315d20c1c078407180421fa41a1859d075e01c40be8575071605940c6847d006204ec5fb8ba905a2195c192418f87b22ec20bec153162a15e4588407180421fa41a1859d00e205c61b2857480e30d0c0388073980609e4086407182a601c2010c7e906c6054c0108073048210d40b7cb0700fe2caa039c36302a600843f48241003d00863f482bb06c6054c1a18021021201ca0b1c89f036620fa039c59d076616fc602827d00e206ec0c9818f06ae059c5fe832480e328dc58a820f15e5008615d834302a60d8c0008163020201cc038802080ff069403f81b303ba213a03fc1dd103900862ce83b30b6616fc0f98c0504fa09dc243807f00420b44192837117ee063c1c6416385760d0c2ce83b30b7e0a04086401f94ae2c1c0b18161156e007c56b41538a7205f40a982b302de0d0a0a9c5390566093c3f4817d0482054c27785330a4e300c0f380f502ae2b3c56c8ac7040228a408083fd14f610fc56941538a720acc0be815302de079a0a9c5390fd20904127824904a616cc141810902a6080c2ba8165031a11f4018830302762fdc08f81e90b7a149c0b84241866e0ce443c4211804e30020f4c0f515b2158c56a413982721a8419741c785560a6c43141c3901a1fe40cc87f28377010c2ba413989620e8a07bc13901ed069643c81b3104d068619984c2829f1f4c41381a90ffd03be0ce80ee81430eb4050409382a2053c04940b5856a02d20bfc17f104d067609c8b2f0865065e30a8bfe82ff08e442d41778b7209620b8c3150a65050e424814310b505be60a8c028287112c25b8294827f0074042801501f204fc4478143041221fa0a1c0f902d220e40738b810cfa184431a8601028612b4163832d02e2113425f816f00da0b9a0b8c0f9008a0b7c433413f802a03e4596801c826b1a9c13140fb84f61a9c33c401d802a00740e0880e803b005400e80f98b9a2262064c331052e127c17d401d810a082400a801d01f201d200ec01d00ee00740428429027a0bb400a82f7026a21c4401808d866e029200ec0850752005445280fb068200b415a808d091a055c064888f003a219a09ac80f10fe044619680a481f7005445280f9901e21fc06ec4a701590296052817681b316cc1da84bb02b210a4317867b001e09940fb807d009903361b686808193051c0a2882a818710a40ea867b029e044409a81e880cb167411b80650a2e0b2c0bd83af0b6611fa059c44d0439021600a8352808f0d9c1ad4035810a181200ac5cd006a011c00a8259113a013417b84a70a7e113444680b3039619ec17180b7019205644328851072e104c0e140b3808e227412c801505ee22340a3844d0cee163c2538499097e19f43348b7d113502b6226801a806b011c24c889d094e20240e080ad006a2142056c015008e096433b858f009a14fc44e84a7093202b4171867b0852115420580b7027a1b2c33e40ad802a011c12c86770b1e227425382f70932114c25f8809111a19f400d81470b8221ec05982fb10c9021e3028669032d02163348b7c808f00540238085039605a41b5819b058601dc19f81ab008a171c42c886f1112225c29783c8810b0dac0438169033601dc19f84a70b8e021442c8889112e0114297814704ae21ba043c36b074e05ec0d58075094e021425d86770852029c3178313019a09942cf813f01b102161b583270932112416184bf00da1a043008170808f005402381c10396171c40d877f0cf60bdc02181ab01b9011e00a83a70932030c33b858f08a602b402384a7097e19f433f86690bea170c17b80fb010a1dfc40287f7010e051c297837e810b126425384bf0d06179c33f85f50cfa17040bf831b0f1a2134016828b07c202140a3828f068a0d1c07c40fb85ee126402180770cf60c6c06ec0b706321fea023c07510aa2054021804710d102b622986770b1e12640d58075094e12fc34186810bce180417b80ad04c6037207cc0fb05fd0376402806d037502b625384bf0cfa17043bf879706de051c199815f015a1e42061c0150336129c22485c71036006c03b8888803f078c5fb4015803e067424c8015113a20dc2538145036a114c25f821d0cfa0e64334888d180614fc1ae8197113500561d48385002a) (q (ReplayFast.packedGroup 6 0x1ce0ee882880e307e411a402587560acc1158179004901be2398bc28097012c16b807300de01c404480938b9a020e44e807f806a226a038c381166501be03e8209059d017e09a80e68097017c16b807300e20ec40bd822b070e0a740af82e10b6612ec026809d0cee0c1429881df0b42067c1b4842104bd0086010804a80bf0b5c039805f016a010c170405f80e20b5c039806f0196025c16b807300de02dc02f80830c8601fa041c34b067a09a4254844f01060f6c0a58215054a226a041c81b0b960b0203fc2d700e6032c170804d0cee0a142d0810e80bf0b5c039806f07620e041a083c305020134254805e80e301dc049406f80fe0b5c03983b100dd017e194807105860aa40858083089e017a049c13f011101fe33d82e0807b08ac0574019803a01cc01e820900320aa201ec089003306d40288019041202140da8b27007900660e681b5039e006400a883280e701cc154820900fd01ce03f8381152a007403f802700e6082409f82cf01262c9c194809b828a0e7424d80b2812708240ab82cf058602e40a280d501a6151453f407f80e6009c00e808900fa0e742e6807d028a01fc03e40898b9a1f7203fc2f5016501f62e6883680e7090c2e38209116101c62e388ac80cb08e43fb40518f8e07043fa403d8f8e072c3c34027804e217201ac45d028a125c0da84ad02ea113425f821d0cfa19fc1a78b810cd211840288180804f009c104830a804f173443240198032009a010c66316c50076032803500e200840b4801d0fa900860328071097600f45938429027a00d418181ab00420dcc40087d510ea22040e081a080e300d4033c5cd10f500e624d81c5007100f601a8793006a173403287d500ce12ec01e8075094e0c0c22b880110ea0334025406782d221ea032c03500c3171c444404f8bf6196201ec3110382072c3bb403988ae039201ac04f0b9a018401a8387085219ec06283b5097618bc0bd806504ca081c117808e806b08243ee8209007a227440483db004613d42538809111a226c0a38035007101861fc804e80a310f410f404f80ee0b82020c085055100fe43f80150fa900f606180d8806f113c0ec40338fae1fac2c887e480572ad416c82db164a07945ab4029862a2e4a004c3950011008e17b8258804305ec2d983b5009a19dc33d8023085100461c28274800b06cc1dd40038aaa0672000c88700220ad40028001164e0adc147886b10ae008405b810301fe205c459839f000500860008459002200841d38b85090e11f432c82b5000a0adc0008b2710d6205c459817303ba08fc07780931129001600080210056004415b82b5009a00dc01480f70cf609e4002803c8007215c1be822904fe189430d81dd000615cc11e402180220ad40008b27056e0084424814f02fd000e0018b2f0441008600084590022000459382b7051e00cc40b837d10ae20fc11481dd073a0084312861b047a14b42b980f7000500de60a84c7172500ce00882b510d500be16381ed0426052431440118022227a010c0c104fd007e25181648023221c12c828f0022007c214804d0cee0bdc09e853f0b1e215c44a82b30aa621ac2b386370c4e08b433d401f80220cd41ba8001051e215c41f82b3072a21ac20381ad16ee205a008c25904660aec021883f115e0e543f48163077a2e0c133400983660462000c00104b20adc15a853906c6035436780111682002444340118f7a10d43dc8b6d14ba083c5a84001805e0004002842900220adc021853906c619ec00f87bd00a2100200fc021003e120c26381e0802300040198429002200dc15984bb076a180c241867700020014017802b08520ed40bd85b3037a03c401ec4010ae607fa01bc3b502f616cc129824909de0dc429981bd0a4e08da019c00100220acc01784290066054401b81fb0c6208da01bc0010852001401780110066054401583b502f616cc141804101e206f411b8685082100ce159800508520ed40bd85b300ba0a0c0788121037a0222017c0e3000100ae081867a805310a41da817b0b660efc33d8677009a008e03e82be80230004003c4bb00660aea002c1010cf5000600882b7056a000421a81010212001c32f400180220adc00287bd000214e41b182b5080214440f384830771008601e8021041a088c5264021969e082c52d401f803e008410b821914b5008652b821b16b900160008011056e0d8c29c82b5000e007c0f0811712f2131c26480050aa22ee40c28bc5007a11f432e859d05d21fa419b814e803f2cac59e8223148500062d68011056e0ad400383bf06c614e400084350202042432f4007800e00260ee8856800f21f40a18826800300041d485b30012007c03381e1022e131c26480070aa207d41848184803f16cc0a68029030a14ac5f24009800216cc246802f16c2078408b84cb0992001c00481d080231fa40108241003e11c400882b30a720d8c2d6816e8023008400f84710fd2090408281070b660aec04f82510136091c0118baf0a22004403081e7026e0574014848b0605008e013804f0896229a00fc7e90482008408285b300460acc29c83630aaa0004015801f06860acc07f85b304e609f40f78133051a12141c6818b024900ae055807f16c1008e08282bb013e0944123824d004e02ac011821100520d0a011c967117a086c4ab40218fd2058c3f481530482) (ReplayFast.packedGroup 6 0xb8a00cc0150022019a00ac0150032006c03b82ce8037000c00a8019058606e402540198412005600c8383002a004403088290b2e007200cc01b002a00440018061105200840b4801900e90056008806100460e0c07e801100c2008c00d8027053202e4001807501c2184c31386110c6a005437580288047006c001801100c201d43ea8023004e017c01c8029802221d2011c0030022018403a80210faa006c25680e101720a7c5c0802f0cfa14fc0c2844f0b1e01bc20540199002113c00c40218022212a00dc01100061e4a00ac14903f9004600882e100420e14008800305860aa40e5808505ae01b400a82cf0a122ddc15e83f104ea006c085401580220aa419b802100060b0c0e58085095a0054085807506a202a40a2812704ba01ec1ce830a802b004400182c3089e00841c280110552000c16182a1095a01b40e58015067e064405d865a802b0b5c00882a9010a128c119801503ba0cdc00182c300da28f430f80530b89008600882a90652062430486010256004400182c30396056a00dc1dd145500662538020802b15544bc81948023004400182e3002a072c04440158b9a004404b8003003201d417b82e3111a0bd400a40198022173403e8083012d0046008802305ee05a400180750052072c18640118046013429f867705ee05a41d48003006a0e0c03a8029147e115c25d85b30022006c40280190ff500462c782d70fb21f3c14f839703da004431b862704d6089c13680b7017d00d601182f702d2000c03a84a70052115c01a801b100a051c172881108162eec0b6403588ae1eec01087ca8053000c3bf877100fe1e5a011c03505a6008c0148157006a115c01f800300ea0ea401b82d5056200f409f845b0fb21f1c0a482ad15a100de001848d01a600dc411882f00321f1a01bc0bb006e052402f8a7903da1f3a01fc0290006008c03a8385006a0b5c01f882f0f8e207c163813f028e0cb41bd807306b6089425185ff0102160a01fc385006e0b1c109860f0c5a017c3e582a1065607742ee82b906f60b742c78081024e109c25240378fb2051407d402f81c202e41ce819680532cb4011c00300b2008c001838314e60ac403a86eb005e0172011c035000601d401b80390046115c04d801b00521f2a01cc3a9067e300c2ce8977152a09f45bf4037800601d401a8457006e00e405a87fa8073026c00d87cf00e21f2a01bc03508ae000c03a80650036021a01ac0030f4e1e1c3b880350f49006e253801a805302ec01c4019858e051c02382de802b033401b40118656037a001c0030022066a001c019002a2c9c00888150fce07040258885031204ac3028b81007e21540148869056a0104254883b1792224c19f830301e611f424381e30a7a000c1c4403f8022006400a8b27102a1f9c0e0804b110a06243028b8103560be40d8883a8053004400c8015164e20543f381890c0a188c0e0825b07520cdc14880eb03ba224c2e9833f1806167429f81ea802b004445280150fcd006612180118052006401f82b5074a00b40308051003200fc020802900220aa419482cf028a126c0464051803200fc0208029002202ba020c3a5056a297c1aa8359067e08c201fc2e1005300fc00c83b3056a00b402180290faa20a401a8880807f173401480110057029c044887b0382012a014c011003200fc0288043056a0b5c0208093067e300c2ce82f901e600a409e81e30a7a0b5c08b849b094e027400d80a50ae615fc015409d8fc604c43e540938032010c008803f0082129c04d809d09360e64049409d815a1f6204dc7c700fe20ba028c03f094e02b4044403f8032004402180238f761fd401a88108033008c00c80610022008c19480dd0551008e01f801105ee008c013801910021f54414849b00a205141ce80b2804700fc01182f700221bac2538065008202b4043c7c70f9608e43e7406585ee1bac02087fb00ca1fd203fc1c100fd00fe00c8011007e009c00e80870fa220943fe81b50135024e0a480b2810f00fc00e81570032008c008880100a21f540a380270752123409640518382027201fc011007e014402ec8610ff61f3c020807e805f017405a807f005e1f1a03fc49b00fd014601f802307520044246805100bb1f644028093105d01460ab804103da00bc55e81470f8d0106143830f00a100fe01183a90b66006400881ab097619dc026805d0cf610a4047858f0a7e02dc09e82650a52045c0918495007e1fec06087ce807f125401f87d90182201201fc495072e010401f808701461f8a01fc03f0735010616384a7097a0102060c1c1011902d63fa802f100902be19481af059d0106195804104e1021e0438186804700440538019011217340e0849b10ca21ec03f80ed111a008c03e402f865600ba053c5cd1011024e24d80ec805f0e74017407f828e0442020c6370c72176c3368478807f1fdc0ee880080230044593808904b201fc00c803f012601f201fc42905ee036c1328bf680230104055838500fe00641d480a7036e004429c80ab007e02d441c80af0fc102d600a87c70f960bbc54a81dd02ae1f640a48acc815f06d409f40ab81f20054044407f8b9a02ac022883700fe0222055c043008a096204ec019013a06bc3d9409d803200743df4071835e01c202fc1b900bd00161ca8004812f02243f4401985ae006200ac4150029)))) (q (q (ReplayFast.packedGroup 5 0x5433b858f00b6014c033800f008d00561bc837700c2056401e400f80420e4c0a380c8800f000c00780290026001a007c1770007000c03b800080070e9c007802d00a2005402d800300c205cc01481ab007a010411f8066802b0f3419f800106a9004e15b8259003a005415982b700262ddc010828f010a00bc033804700c20c5c19c837905d5004e009802e802b0adc00a8047004206cc0174015802a007633d8001070e031c0bd83b508520acc04782af059a08ba00ac2b704b1004e032819900cd003e1048001001d00460108061037e011a007c0e306a9002e00c8067056a00d2001c3a7006200cc02c800b0026003c06884bb002201b401b804b0006007403d401180b200cc018807500220064038806f0a8e0122008c0310066004c0078059074e034425d8010802700641d38659016e10a40058059006600c403a838500e200fc03780270452164459c81d680170e9c1c283c500622ddc023805900660e9c1c280130016013c01d400b870a0e9c01980130062016400a800b004500561c283a70066004c00a82470a1100561c283a7006600c402c86b1091219ec193807516ee011c0bc8371058a006404180150d3a01c202cc509006600c403a80190c8600dc03880270a82012609c80588027064c009847d0c5d00ee22d842901aa020c00c805f08962c4c52c816115b500ce19f836a80630e1401d80330062064c23e86b102062a5a01dc03b010e196201dc03b06762c9c04386b10cf611f432e811d0116018c02481070a11012608982b501aa020c03e85390091021e01d80ff0a1100ee1d38385031a064c23e86b103460314132800c80630e9c1c281d5006606340c9847d0d62068c062803b019e00c4000811480670e1404c809103a60282009c18d03262eac0094023812a0e9c0d3865c803f0ecc115801f013e0e2c01182888007000c01940858006108a041c0030d9d020600181c68003000c000407f800603d203ec00306c501ee00187c880e7000c3ab407180061e52037c0030f1d01b600187cc80cf000c43540658006229a030c003102d017e001879e80bb000c2e7405b8006225202cc0030f45015e00188aa80a7000c45740518006221a025c0030fd5011e00187e8807f000c3c5403d8006215a01cc003103100de001876e806b000c3d4402f800620fa015c003108100a600188b2804f000c3d5402384561c2c5c540218006227a00ec293045202f200dc00308a100660018056802b000c06a845b0f562fec43640118006015c3d54003802a0b842e68019000600540088067106e007425d805b0155006600a80110055000e00181b900960062001c0150006) (ReplayFast.packedGroup 3 0x44593853901aa020c5af833300b5004600c8035007a000c006802b007206a411c400f803200d400083cd0026002c03e8b270052003600c80350006016c01780b100c100260a082c90252117c08d400786022e62002c02106720aac003800d005e006c12c800900ce0f0418b834917021904002400983e2014c004837906ee0dd4030803d00a2004c012801e801b000c00d4007839206cc01a802f0007001c021800304b1001e0018021000e1724014400789760ed42d980030102001c17b804d011e14a42958527001e2f2c5c2862f018a011c008812304ca0564251800d03ee01f402b8051025e2ad2007c02105ee)) (q (ReplayFast.packedGroup 2 0x5ac074860f00d201ac23b85f507ca002400b80790305002e1048007801625dc0058019006a003c1a0800d164e0114003853900fa03540418155007900360058047001a00a2007c00b06a9003600c80350006003402d802f00c2019c02a83a5005a0142005c047003200d40008341056a002c00983cd001e) (q (ReplayFast.packedGroup 1 0x41aa8019006a002c0288007075200045cc806106fa000c01784b702ea01cc2dc83b7064e0cfc02e805300fe011c02d86a3025606a41cc82c71792) (ReplayFast.packedGroup 0 0x8005012d000600c80350016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18239 : (runProg 6 (evenMask 217) (s18239,get4 s18239 0) p18239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h39 h56 h62 h64 h80 h84 h100 h103 h108 h120 h124 h126
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u100 Z2276 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2282 100) 108) 124)
  have u112 := (R u124 (R u108 (R u100 Z2285 100) 108) 124)
  have u76 := (R u124 (R u108 (R u100 Z2288 100) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s18239 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5125 u62 62) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z992 20),Z6616,(R u20 Z992 20),(R u20 Z992 20)⟩,(R u100 Z1857 100),Z3434⟩,⟨⟨Z247,(R (R (R Z5636 u62 62) u106 106) u126 126),Z247,Z247⟩,⟨Z1184,(R Z7068 u80 80),Z1184,Z1184⟩,(R u109 Z2316 109),Z3760⟩,⟨⟨Z385,Z6080,Z385,Z385⟩,⟨Z1384,(R Z7432 u80 80),Z1384,Z1384⟩,(R u49 Z2578 49),Z4206⟩,⟨⟨Z682,Z6386,Z682,Z682⟩,(R u93 Z1527 93),(R u49 Z2895 49),Z4770⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5230 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1008 20),(R Z6733 u80 80),(R u20 Z1008 20),(R u20 Z1008 20)⟩,Z1957,Z3533⟩,⟨⟨Z288,(R (R Z5752 u62 62) u126 126),Z288,Z288⟩,⟨(R u20 Z1213 20),Z7175,(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R u45 Z2338 45),Z3885⟩,⟨⟨(R u65 Z446 65),Z6138,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,Z7504,Z1410,Z1410⟩,(R u124 (R u100 Z2662 100) 124),(R Z4350 u112 112)⟩,⟨⟨(R Z771 u80 80),Z6452,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u29 Z1569 29),(R u124 (R u108 Z3086 108) 124),(R (R Z4874 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5306 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1119,Z6800,Z1119,Z1119⟩,(R u39 Z1998 39),Z3614⟩,⟨⟨(R u39 Z320 39),Z5974,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z7296 u80 80),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,(R u49 Z2498 49),(R Z4062 u76 76)⟩,⟨⟨Z516,Z6210,Z516,Z516⟩,⟨(R u124 Z1452 124),Z7557,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u56 (R u39 Z2795 39) 56),(R Z4535 u112 112)⟩,⟨⟨Z790,Z6500,Z790,Z790⟩,(R Z1653 u80 80),(R Z3260 u128 128),(R Z4926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5530 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,Z6918,Z1148,Z1148⟩,(R (R Z2133 u106 106) u107 107),Z3680⟩,⟨⟨Z357,Z6012,Z357,Z357⟩,⟨Z1336,(R Z7399 u80 80),Z1336,Z1336⟩,(R u113 Z2519 113),Z4130⟩,⟨⟨Z570,(R Z6314 u80 80),Z570,Z570⟩,⟨(R u93 Z1490 93),Z7725,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u64 (R u56 Z2845 56) 64),(R (R Z4731 u62 62) u126 126)⟩,⟨⟨(R Z930 u84 84),Z6554,(R Z930 u84 84),(R Z930 u84 84)⟩,(R u100 Z1750 100),Z3351,(R (R (R Z5027 u62 62) u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5146 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z996 20),Z6654,(R u20 Z996 20),(R u20 Z996 20)⟩,(R u108 (R u100 Z1861 100) 108),Z3454⟩,⟨⟨Z267,(R (R Z5652 u62 62) u126 126),Z267,Z267⟩,⟨Z1196,(R Z7074 u80 80),Z1196,Z1196⟩,(R u109 Z2320 109),Z3823⟩,⟨⟨Z398,Z6102,Z398,Z398⟩,⟨Z1390,(R Z7442 u80 80),Z1390,Z1390⟩,(R u49 Z2589 49),Z4212⟩,⟨⟨Z695,Z6410,Z695,Z695⟩,(R u93 Z1532 93),(R (R Z2967 u60 60) u62 62),Z4804⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5245 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),Z6768,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1969,Z3542⟩,⟨⟨Z293,(R (R Z5816 u62 62) u126 126),Z293,Z293⟩,⟨(R u20 Z1218 20),(R Z7191 u80 80),(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R u45 (R u39 Z2384 39) 45),Z3984⟩,⟨⟨Z462,Z6150,Z462,Z462⟩,⟨Z1414,Z7516,Z1414,Z1414⟩,(R u113 Z2719 113),Z4424⟩,⟨⟨Z778,Z6460,Z778,Z778⟩,(R u93 Z1583 93),(R u124 Z3093 124),(R (R (R Z4896 u62 62) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5438 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1125,Z6810,Z1125,Z1125⟩,(R u39 Z2032 39),Z3633⟩,⟨⟨Z334,Z5984,Z334,Z334⟩,⟨(R u29 Z1260 29),Z7312,(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u113 Z2507 113),(R Z4076 u76 76)⟩,⟨⟨Z531,Z6238,Z531,Z531⟩,⟨(R u29 Z1470 29),Z7582,(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2828,(R (R Z4548 u62 62) u126 126)⟩,⟨⟨Z794,Z6512,Z794,Z794⟩,(R (R Z1657 u80 80) u128 128),(R u64 (R u56 Z3273 56) 64),(R (R Z4961 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u20 Z149 20),(R (R (R Z5575 u62 62) u107 107) u126 126),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1169,(R Z6935 u80 80),Z1169,Z1169⟩,Z2209,Z3716⟩,⟨⟨Z364,Z6030,Z364,Z364⟩,⟨Z1347,(R Z7406 u80 80),Z1347,Z1347⟩,(R u49 Z2525 49),Z4146⟩,⟨⟨Z582,(R Z6330 u80 80),Z582,Z582⟩,⟨(R u93 Z1494 93),Z7808,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u64 (R u56 Z2849 56) 64),(R Z4737 u76 76)⟩,⟨⟨Z934,Z6580,Z934,Z934⟩,(R (R Z1817 u103 103) u107 107),Z3375,(R (R (R (R Z5049 u62 62) u76 76) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5176 u62 62) u106 106) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1000 20),Z6664,(R u20 Z1000 20),(R u20 Z1000 20)⟩,(R u100 Z1867 100),Z3463⟩,⟨⟨Z275,(R (R Z5693 u107 107) u112 112),Z275,Z275⟩,⟨(R u20 Z1202 20),Z7084,(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u109 Z2326 109),Z3856⟩,⟨⟨(R Z403 u80 80),Z6114,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1395,(R Z7463 u80 80),Z1395,Z1395⟩,(R u113 Z2605 113),(R Z4236 u112 112)⟩,⟨⟨(R Z720 u80 80),Z6418,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u29 Z1554 29),Z3018,(R (R Z4824 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5257,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1091,(R Z6782 u80 80),Z1091,Z1091⟩,Z1974,Z3572⟩,⟨⟨Z297,(R (R (R Z5862 u62 62) u107 107) u126 126),Z297,Z297⟩,⟨Z1229,Z7207,Z1229,Z1229⟩,(R u45 Z2394 45),(R Z4032 u112 112)⟩,⟨⟨Z478,Z6170,Z478,Z478⟩,⟨Z1419,Z7533,Z1419,Z1419⟩,Z2779,(R (R Z4463 u62 62) u126 126)⟩,⟨⟨Z782,Z6472,Z782,Z782⟩,(R u93 Z1593 93),(R u45 (R u29 Z3121 29) 45),(R Z4907 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5462 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1135,Z6823,Z1135,Z1135⟩,(R u56 (R u39 Z2040 39) 56),Z3642⟩,⟨⟨(R Z349 u103 103),Z5992,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1292 93),Z7335,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2511 113),(R (R Z4096 u76 76) u106 106)⟩,⟨⟨Z555,Z6270,Z555,Z555⟩,⟨(R u29 Z1477 29),Z7623,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2836 u103 103) u120 120),(R (R (R Z4667 u62 62) u106 106) u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6534,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u49 (R u1 Z1678 1) 49),Z3318,(R Z4979 u76 76)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z5589,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1173,Z6951,Z1173,Z1173⟩,(R u45 Z2297 45),Z3722⟩,⟨⟨Z369,Z6052,Z369,Z369⟩,⟨Z1356,(R Z7417 u80 80),Z1356,Z1356⟩,(R u113 Z2552 113),(R Z4170 u112 112)⟩,⟨⟨(R Z591 u44 44),Z6354,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 Z1499 93),Z7844,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u56 Z2853 56),(R (R (R Z4749 u62 62) u76 76) u126 126)⟩,⟨⟨Z980,Z6588,Z980,Z980⟩,(R u100 Z1848 100),Z3394,(R Z5067 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5186 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1004 20),Z6676,(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z1937,Z3510⟩,⟨⟨Z284,(R (R Z5723 u62 62) u126 126),Z284,Z284⟩,⟨(R u20 Z1207 20),Z7099,(R u20 Z1207 20),(R u20 Z1207 20)⟩,(R u45 Z2331 45),Z3875⟩,⟨⟨(R u1 Z408 1),Z6130,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1406,Z7490,Z1406,Z1406⟩,(R u113 Z2615 113),Z4324⟩,⟨⟨Z746,Z6430,Z746,Z746⟩,(R u29 Z1565 29),(R u124 Z3026 124),(R Z4854 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5283 u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1111,Z6793,Z1111,Z1111⟩,(R u39 Z1984 39),Z3578⟩,⟨⟨Z308,Z5962,Z308,Z308⟩,⟨(R Z1248 u84 84),Z7285,(R Z1248 u84 84),(R Z1248 u84 84)⟩,(R u45 Z2398 45),(R Z4050 u76 76)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z6198,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u20 Z1430 20),Z7543,(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R (R Z2784 u120 120) u126 126),(R Z4494 u112 112)⟩,⟨⟨Z786,Z6480,Z786,Z786⟩,Z1623,Z3211,(R (R Z4916 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5508 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1142,Z6859,Z1142,Z1142⟩,(R u100 Z2069 100),Z3649⟩,⟨⟨Z353,Z6000,Z353,Z353⟩,⟨Z1321,Z7349,Z1321,Z1321⟩,(R u113 Z2515 113),(R (R (R Z4115 u62 62) u76 76) u126 126)⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z6298 u80 80),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u93 Z1486 93),Z7680,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u56 Z2841 56),(R (R (R Z4702 u62 62) u112 112) u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6546,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u113 (R u65 Z1705 65) 113),Z3333,(R (R (R Z5000 u62 62) u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5603 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1179,Z7055,Z1179,Z1179⟩,(R u45 Z2306 45),Z3737⟩,⟨⟨Z378,Z6068,Z378,Z378⟩,⟨Z1380,(R Z7425 u80 80),Z1380,Z1380⟩,(R u113 Z2557 113),Z4194⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6370,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u29 Z1503 29),(R u64 (R u56 Z2857 56) 64),Z4757⟩,⟨⟨(R Z986 u84 84),Z6608,(R Z986 u84 84),(R Z986 u84 84)⟩,(R u108 (R u100 Z1852 100) 108),Z3422,(R Z5110 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5129,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z993 20),Z6618,(R u20 Z993 20),(R u20 Z993 20)⟩,(R u108 (R u100 Z1858 100) 108),Z3436⟩,⟨⟨Z261,(R (R Z5638 u107 107) u112 112),Z261,Z261⟩,⟨Z1190,(R Z7069 u80 80),Z1190,Z1190⟩,(R u109 Z2317 109),Z3761⟩,⟨⟨Z389,Z6082,Z389,Z389⟩,⟨Z1385,(R Z7436 u80 80),Z1385,Z1385⟩,(R u49 Z2579 49),Z4208⟩,⟨⟨Z692,Z6402,Z692,Z692⟩,(R u93 Z1528 93),(R u113 Z2933 113),Z4773⟩⟩,⟨⟨⟨Z35,(R (R Z5233 u62 62) u126 126),Z35,Z35⟩,⟨(R u20 Z1009 20),Z6752,(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z1962,Z3536⟩,⟨⟨Z290,(R (R (R Z5800 u62 62) u106 106) u126 126),Z290,Z290⟩,⟨(R u56 (R u20 Z1214 20) 56),Z7176,(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,(R u109 Z2364 109),Z3888⟩,⟨⟨(R u65 Z447 65),Z6140,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,Z7506,Z1411,Z1411⟩,(R u124 (R u100 Z2668 100) 124),(R (R Z4362 u62 62) u126 126)⟩,⟨⟨(R Z773 u80 80),Z6454,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u93 Z1580 93),(R u124 Z3087 124),(R (R Z4884 u106 106) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z5312 u62 62) u126 126),Z88,Z88⟩,⟨Z1121,Z6801,Z1121,Z1121⟩,(R u39 Z2001 39),Z3616⟩,⟨⟨Z321,Z5978,Z321,Z321⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z7299 u80 80),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,(R u49 Z2503 49),(R Z4070 u76 76)⟩,⟨⟨Z518,Z6212,Z518,Z518⟩,⟨(R (R Z1460 u76 76) u84 84),Z7559,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u56 Z2796 56),(R Z4536 u112 112)⟩,⟨⟨Z791,Z6502,Z791,Z791⟩,(R Z1654 u128 128),(R Z3261 u128 128),(R (R Z4931 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5537 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1154,(R Z6932 u80 80),Z1154,Z1154⟩,Z2156,Z3684⟩,⟨⟨Z358,Z6014,Z358,Z358⟩,⟨Z1341,(R Z7400 u80 80),Z1341,Z1341⟩,(R u113 Z2521 113),Z4138⟩,⟨⟨Z576,(R Z6318 u80 80),Z576,Z576⟩,⟨(R u93 Z1491 93),Z7761,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u56 Z2846 56),(R (R Z4732 u62 62) u126 126)⟩,⟨⟨(R Z931 u84 84),Z6556,(R Z931 u84 84),(R Z931 u84 84)⟩,(R u100 Z1751 100),Z3352,(R (R (R (R Z5040 u62 62) u76 76) u106 106) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5147,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z997 20),Z6656,(R u20 Z997 20),(R u20 Z997 20)⟩,(R u108 (R u100 Z1862 100) 108),Z3455⟩,⟨⟨Z269,(R Z5658 u112 112),Z269,Z269⟩,⟨Z1198,(R Z7076 u80 80),Z1198,Z1198⟩,(R u109 Z2321 109),Z3830⟩,⟨⟨(R Z400 u80 80),Z6106,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1391,(R Z7445 u80 80),Z1391,Z1391⟩,(R u113 Z2602 113),Z4220⟩,⟨⟨Z714,Z6412,Z714,Z714⟩,(R u93 Z1534 93),(R Z2970 u60 60),(R Z4808 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5249,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),(R Z6779 u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1971,Z3543⟩,⟨⟨Z294,(R (R (R (R Z5845 u62 62) u106 106) u112 112) u126 126),Z294,Z294⟩,⟨(R u56 (R u20 Z1219 20) 56),(R Z7196 u80 80),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,(R u45 Z2385 45),Z4016⟩,⟨⟨Z471,Z6152,Z471,Z471⟩,⟨(R u20 Z1415 20),Z7517,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u113 Z2720 113),Z4434⟩,⟨⟨Z779,Z6462,Z779,Z779⟩,(R u93 Z1590 93),(R u124 (R u108 Z3094 108) 124),(R Z4897 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5441 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1132,Z6812,Z1132,Z1132⟩,(R u56 (R u39 Z2033 39) 56),Z3635⟩,⟨⟨Z343,Z5986,Z343,Z343⟩,⟨(R u93 Z1281 93),Z7314,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2508 113),(R Z4078 u76 76)⟩,⟨⟨Z534,Z6242,Z534,Z534⟩,⟨(R u29 Z1473 29),Z7583,(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2831,(R Z4603 u112 112)⟩,⟨⟨Z795,Z6514,Z795,Z795⟩,(R (R Z1658 u80 80) u128 128),(R u64 Z3274 64),(R (R (R Z4964 u62 62) u76 76) u126 126)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R (R Z5579 u62 62) u112 112) u126 126),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1170,(R Z6936 u80 80),Z1170,Z1170⟩,(R Z2210 u44 44),Z3718⟩,⟨⟨Z365,(R Z6042 u80 80),Z365,Z365⟩,⟨Z1348,(R Z7411 u80 80),Z1348,Z1348⟩,(R u49 Z2528 49),Z4148⟩,⟨⟨Z586,(R Z6334 u80 80),Z586,Z586⟩,⟨(R u93 Z1496 93),Z7810,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u56 Z2850 56),(R Z4738 u76 76)⟩,⟨⟨Z936,Z6582,Z936,Z936⟩,(R u100 Z1845 100),Z3385,(R (R Z5050 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5178 u107 107) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1001 20),Z6666,(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R u45 (R u39 Z1873 39) 45),Z3464⟩,⟨⟨Z277,(R (R (R Z5696 u62 62) u107 107) u126 126),Z277,Z277⟩,⟨Z1204,Z7087,Z1204,Z1204⟩,(R u109 Z2328 109),Z3861⟩,⟨⟨(R Z404 u80 80),Z6118,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1396,(R Z7464 u80 80),Z1396,Z1396⟩,(R u113 Z2612 113),(R (R Z4246 u62 62) u126 126)⟩,⟨⟨(R Z721 u80 80),Z6420,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u29 Z1555 29),(R Z3020 u60 60),(R (R Z4836 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5259,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,(R Z6785 u80 80),Z1095,Z1095⟩,Z1975,Z3574⟩,⟨⟨Z298,(R (R (R Z5868 u62 62) u112 112) u126 126),Z298,Z298⟩,⟨Z1230,Z7227,Z1230,Z1230⟩,(R u45 Z2395 45),(R (R Z4042 u62 62) u126 126)⟩,⟨⟨Z491,Z6178,Z491,Z491⟩,⟨(R u20 Z1421 20),Z7540,(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R (R Z2781 u120 120) u126 126),Z4471⟩,⟨⟨Z783,Z6474,Z783,Z783⟩,(R u93 Z1594 93),(R u109 (R u93 Z3147 93) 109),(R Z4908 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5479 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1136,Z6831,Z1136,Z1136⟩,(R u56 Z2044 56),Z3644⟩,⟨⟨(R Z350 u103 103),Z5994,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1293 93),Z7344,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2512 113),(R (R Z4100 u76 76) u107 107)⟩,⟨⟨(R Z559 u76 76),Z6274,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1483 29),Z7625,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R (R Z2837 u103 103) u120 120),(R (R (R Z4668 u62 62) u106 106) u126 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6536,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u49 (R u1 Z1679 1) 49),Z3319,(R (R Z4986 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z5593 u112 112),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1175,Z7029,Z1175,Z1175⟩,(R u45 Z2298 45),Z3724⟩,⟨⟨Z370,Z6054,Z370,Z370⟩,⟨Z1358,(R Z7418 u80 80),Z1358,Z1358⟩,(R u113 Z2553 113),(R Z4171 u112 112)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6358,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,Z7846,Z1500,Z1500⟩,(R u64 (R u56 Z2854 56) 64),Z4751⟩,⟨⟨(R Z983 u84 84),Z6592,(R Z983 u84 84),(R Z983 u84 84)⟩,(R u108 (R u100 Z1849 100) 108),Z3395,(R Z5068 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5192 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1005 20),Z6678,(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z1940,Z3528⟩,⟨⟨Z285,(R (R (R Z5736 u62 62) u106 106) u126 126),Z285,Z285⟩,⟨(R u56 (R u20 Z1208 20) 56),Z7148,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,(R u45 Z2333 45),Z3881⟩,⟨⟨Z429,Z6132,Z429,Z429⟩,⟨Z1407,Z7493,Z1407,Z1407⟩,(R u113 Z2616 113),Z4326⟩,⟨⟨Z747,Z6432,Z747,Z747⟩,(R u29 Z1566 29),(R u124 Z3030 124),(R (R Z4857 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5301 u62 62) u107 107) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,Z6794,Z1114,Z1114⟩,(R u39 Z1987 39),Z3591⟩,⟨⟨(R u39 Z309 39),Z5966,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z7293 u80 80),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,(R u109 Z2424 109),(R Z4052 u76 76)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z6200,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1440,Z7544,Z1440,Z1440⟩,(R Z2785 u126 126),(R (R Z4506 u62 62) u126 126)⟩,⟨⟨Z787,Z6486,Z787,Z787⟩,Z1627,Z3237,(R (R (R Z4919 u62 62) u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5516 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1143,Z6869,Z1143,Z1143⟩,(R (R (R Z2080 u103 103) u112 112) u120 120),Z3651⟩,⟨⟨Z354,Z6006,Z354,Z354⟩,⟨Z1323,Z7373,Z1323,Z1323⟩,(R u113 Z2516 113),(R (R (R Z4116 u62 62) u76 76) u126 126)⟩,⟨⟨(R (R Z563 u76 76) u107 107),(R Z6302 u80 80),(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,⟨(R u93 Z1487 93),Z7706,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u64 (R u56 Z2842 56) 64),(R (R (R Z4703 u62 62) u112 112) u126 126)⟩,⟨⟨Z883,Z6548,Z883,Z883⟩,Z1712,Z3335,(R (R Z5007 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5606 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1180,Z7057,Z1180,Z1180⟩,(R u45 Z2312 45),Z3756⟩,⟨⟨Z379,Z6070,Z379,Z379⟩,⟨Z1381,(R Z7426 u80 80),Z1381,Z1381⟩,(R u113 Z2558 113),Z4198⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6372,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u29 Z1505 29),(R u64 (R u56 Z2858 56) 64),Z4759⟩,⟨⟨Z988,Z6610,Z988,Z988⟩,(R u108 (R u100 Z1853 100) 108),Z3427,(R (R Z5113 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5136 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z994 20),Z6620,(R u20 Z994 20),(R u20 Z994 20)⟩,(R u108 (R u100 Z1859 100) 108),Z3451⟩,⟨⟨Z262,(R (R (R Z5641 u62 62) u107 107) u126 126),Z262,Z262⟩,⟨Z1193,(R Z7070 u80 80),Z1193,Z1193⟩,(R u109 Z2318 109),Z3763⟩,⟨⟨Z391,Z6086,Z391,Z391⟩,⟨Z1386,(R Z7438 u80 80),Z1386,Z1386⟩,(R u49 Z2587 49),Z4210⟩,⟨⟨Z693,Z6404,Z693,Z693⟩,(R u93 Z1529 93),(R u113 Z2934 113),(R Z4779 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5235,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1015 20),Z6753,(R u20 Z1015 20),(R u20 Z1015 20)⟩,Z1966,Z3538⟩,⟨⟨Z291,(R (R (R Z5805 u62 62) u107 107) u126 126),Z291,Z291⟩,⟨Z1215,Z7177,Z1215,Z1215⟩,Z2382,(R Z3976 u76 76)⟩,⟨⟨Z455,Z6146,Z455,Z455⟩,⟨Z1412,Z7507,Z1412,Z1412⟩,(R u49 Z2682 49),Z4370⟩,⟨⟨(R Z774 u80 80),Z6456,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u93 Z1581 93),(R u124 (R u108 Z3088 108) 124),(R (R (R Z4887 u62 62) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5426 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1122,Z6806,Z1122,Z1122⟩,(R u39 Z2003 39),Z3620⟩,⟨⟨Z328,Z5980,Z328,Z328⟩,⟨Z1254,(R Z7302 u80 80),Z1254,Z1254⟩,(R u49 Z2505 49),(R Z4072 u76 76)⟩,⟨⟨Z519,Z6214,Z519,Z519⟩,⟨(R u29 Z1468 29),Z7572,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u56 (R u39 Z2797 39) 56),(R (R Z4546 u62 62) u126 126)⟩,⟨⟨Z792,Z6504,Z792,Z792⟩,(R (R Z1655 u80 80) u128 128),Z3263,(R (R Z4932 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5540 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1158,(R Z6933 u80 80),Z1158,Z1158⟩,(R Z2158 u44 44),Z3688⟩,⟨⟨Z361,Z6016,Z361,Z361⟩,⟨Z1344,(R Z7403 u80 80),Z1344,Z1344⟩,(R u49 Z2523 49),Z4140⟩,⟨⟨Z577,(R Z6320 u80 80),Z577,Z577⟩,⟨(R u93 Z1492 93),Z7787,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u56 Z2847 56),(R Z4733 u76 76)⟩,⟨⟨(R Z932 u84 84),Z6572,(R Z932 u84 84),(R Z932 u84 84)⟩,(R Z1763 u106 106),Z3359,(R (R (R Z5042 u76 76) u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5160 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z998 20),Z6658,(R u20 Z998 20),(R u20 Z998 20)⟩,(R u100 Z1863 100),Z3460⟩,⟨⟨Z270,(R (R Z5661 u62 62) u126 126),Z270,Z270⟩,⟨Z1200,(R Z7077 u80 80),Z1200,Z1200⟩,(R u109 Z2324 109),Z3848⟩,⟨⟨(R Z401 u80 80),(R Z6110 u80 80),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1393,(R Z7448 u80 80),Z1393,Z1393⟩,(R u113 Z2603 113),(R Z4232 u107 107)⟩,⟨⟨(R Z718 u80 80),Z6414,(R Z718 u80 80),(R Z718 u80 80)⟩,(R Z1552 u126 126),(R u124 Z2987 124),(R (R Z4811 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5253 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),(R Z6780 u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1972,Z3564⟩,⟨⟨Z295,(R (R (R Z5852 u62 62) u106 106) u126 126),Z295,Z295⟩,⟨(R u56 (R u20 Z1220 20) 56),Z7203,(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,(R u45 Z2386 45),(R Z4028 u107 107)⟩,⟨⟨Z472,Z6154,Z472,Z472⟩,⟨Z1416,Z7523,Z1416,Z1416⟩,Z2734,(R Z4450 u112 112)⟩,⟨⟨Z780,Z6464,Z780,Z780⟩,(R u93 Z1591 93),(R u124 (R u108 Z3098 108) 124),(R (R Z4903 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5452 u62 62) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1133,Z6813,Z1133,Z1133⟩,(R u56 (R u39 Z2038 39) 56),Z3639⟩,⟨⟨Z347,Z5988,Z347,Z347⟩,⟨(R u93 Z1286 93),Z7315,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2509 113),(R Z4086 u76 76)⟩,⟨⟨Z536,Z6246,Z536,Z536⟩,⟨(R u29 Z1474 29),Z7606,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R Z2834 u103 103) u120 120),(R (R Z4614 u62 62) u126 126)⟩,⟨⟨Z796,Z6518,Z796,Z796⟩,(R u49 (R u1 Z1669 1) 49),(R u64 (R u56 Z3284 56) 64),(R (R Z4974 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z5580 u112 112),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1171,(R Z6938 u80 80),Z1171,Z1171⟩,(R Z2211 u44 44),Z3719⟩,⟨⟨Z366,Z6046,Z366,Z366⟩,⟨Z1349,(R Z7412 u80 80),Z1349,Z1349⟩,(R u49 Z2530 49),Z4156⟩,⟨⟨(R Z588 u44 44),(R Z6336 u80 80),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1497 93),Z7833,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u64 (R u56 Z2851 56) 64),(R Z4740 u76 76)⟩,⟨⟨(R u20 Z941 20),Z6584,(R u20 Z941 20),(R u20 Z941 20)⟩,(R u108 (R u100 Z1846 100) 108),Z3392,(R (R (R Z5056 u62 62) u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5181 u62 62) u107 107) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1002 20),Z6668,(R u20 Z1002 20),(R u20 Z1002 20)⟩,Z1924,Z3465⟩,⟨⟨Z281,(R (R (R Z5700 u62 62) u112 112) u126 126),Z281,Z281⟩,⟨(R u56 Z1205 56),Z7089,(R u56 Z1205 56),(R u56 Z1205 56)⟩,Z2329,Z3866⟩,⟨⟨(R Z405 u80 80),Z6122,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1402,(R Z7474 u80 80),Z1402,Z1402⟩,(R u113 Z2613 113),(R (R Z4247 u62 62) u126 126)⟩,⟨⟨Z722,Z6426,Z722,Z722⟩,(R u29 Z1556 29),(R Z3023 u60 60),(R Z4844 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5263 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1107,(R Z6787 u80 80),Z1107,Z1107⟩,Z1976,Z3575⟩,⟨⟨Z299,Z5954,Z299,Z299⟩,⟨Z1235,Z7233,Z1235,Z1235⟩,(R u45 (R u39 Z2396 39) 45),(R (R Z4044 u62 62) u126 126)⟩,⟨⟨Z502,Z6182,Z502,Z502⟩,⟨(R u20 Z1424 20),Z7541,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R (R Z2782 u120 120) u126 126),(R Z4488 u106 106)⟩,⟨⟨Z784,Z6476,Z784,Z784⟩,(R u93 Z1595 93),(R u109 (R u93 Z3150 93) 109),(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5497 u62 62) u107 107) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1137,Z6833,Z1137,Z1137⟩,Z2045,Z3645⟩,⟨⟨(R Z351 u103 103),Z5996,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1304,Z7347,Z1304,Z1304⟩,(R u113 Z2513 113),(R (R Z4102 u76 76) u112 112)⟩,⟨⟨(R (R Z560 u76 76) u107 107),Z6278,(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,⟨(R u93 Z1484 93),Z7678,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2838 u103 103) u120 120),(R (R (R Z4687 u62 62) u107 107) u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6538,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u113 (R u65 Z1695 65) 113),Z3320,(R (R (R Z4989 u62 62) u76 76) u126 126)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5596 u62 62) u126 126),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1177,(R Z7053 u80 80),Z1177,Z1177⟩,(R u45 Z2299 45),Z3733⟩,⟨⟨Z372,Z6056,Z372,Z372⟩,⟨Z1360,(R Z7419 u80 80),Z1360,Z1360⟩,(R u113 Z2554 113),(R Z4172 u112 112)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6366,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u29 Z1501 29),(R u64 (R u56 Z2855 56) 64),Z4754⟩,⟨⟨(R Z984 u84 84),Z6596,(R Z984 u84 84),(R Z984 u84 84)⟩,(R u100 Z1850 100),Z3397,(R (R Z5071 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5217 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1006 20),Z6682,(R u20 Z1006 20),(R u20 Z1006 20)⟩,Z1943,Z3530⟩,⟨⟨Z286,(R (R (R Z5741 u62 62) u107 107) u126 126),Z286,Z286⟩,⟨Z1209,Z7163,Z1209,Z1209⟩,(R u45 Z2334 45),Z3883⟩,⟨⟨(R u65 Z434 65),Z6134,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,Z7495,Z1408,Z1408⟩,(R u113 Z2617 113),Z4334⟩,⟨⟨Z748,Z6436,Z748,Z748⟩,(R u29 Z1567 29),(R u124 Z3032 124),Z4858⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5302 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1117,Z6795,Z1117,Z1117⟩,(R u39 Z1990 39),Z3594⟩,⟨⟨(R u39 Z310 39),(R Z5970 u80 80),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z7294 u80 80),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,(R u64 Z2455 64),(R Z4054 u76 76)⟩,⟨⟨Z512,Z6202,Z512,Z512⟩,⟨(R u124 Z1443 124),Z7552,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R (R Z2786 u120 120) u126 126),Z4520⟩,⟨⟨Z788,Z6494,Z788,Z788⟩,Z1637,Z3255,(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5519 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1145,Z6874,Z1145,Z1145⟩,(R u45 Z2084 45),Z3672⟩,⟨⟨Z355,Z6008,Z355,Z355⟩,⟨Z1328,Z7390,Z1328,Z1328⟩,(R u113 Z2517 113),Z4122⟩,⟨⟨Z566,(R Z6306 u80 80),Z566,Z566⟩,⟨(R u93 Z1488 93),Z7718,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u56 Z2843 56),(R (R (R Z4704 u62 62) u112 112) u126 126)⟩,⟨⟨(R u20 Z894 20),Z6550,(R u20 Z894 20),(R u20 Z894 20)⟩,(R Z1735 u36 36),Z3337,(R (R (R Z5010 u62 62) u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5620 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,Z7062,Z1181,Z1181⟩,(R u109 Z2313 109),Z3758⟩,⟨⟨Z380,Z6072,Z380,Z380⟩,⟨Z1382,(R Z7428 u80 80),Z1382,Z1382⟩,Z2574,Z4202⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6378,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u29 Z1506 29),(R u56 Z2859 56),(R Z4763 u112 112)⟩,⟨⟨(R u20 Z990 20),Z6612,(R u20 Z990 20),(R u20 Z990 20)⟩,(R u100 Z1854 100),Z3432,Z5115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5143 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z995 20),Z6624,(R u20 Z995 20),(R u20 Z995 20)⟩,(R u100 Z1860 100),Z3452⟩,⟨⟨Z263,(R (R (R Z5645 u62 62) u112 112) u126 126),Z263,Z263⟩,⟨Z1195,(R Z7071 u80 80),Z1195,Z1195⟩,(R u109 Z2319 109),Z3765⟩,⟨⟨Z395,Z6088,Z395,Z395⟩,⟨Z1388,(R Z7439 u80 80),Z1388,Z1388⟩,(R u49 Z2588 49),Z4211⟩,⟨⟨Z694,Z6406,Z694,Z694⟩,(R u93 Z1531 93),Z2942,(R (R Z4782 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5242 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1042,Z6765,Z1042,Z1042⟩,Z1968,Z3540⟩,⟨⟨Z292,(R (R (R Z5809 u62 62) u112 112) u126 126),Z292,Z292⟩,⟨(R u56 Z1217 56),(R Z7190 u80 80),(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u45 Z2383 45),Z3980⟩,⟨⟨Z459,Z6148,Z459,Z459⟩,⟨Z1413,Z7514,Z1413,Z1413⟩,(R u113 Z2708 113),(R (R Z4414 u62 62) u126 126)⟩,⟨⟨Z776,Z6458,Z776,Z776⟩,(R u93 Z1582 93),(R u124 (R u108 Z3092 108) 124),(R (R (R Z4892 u62 62) u107 107) u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5429 u62 62) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1124,Z6807,Z1124,Z1124⟩,Z2030,Z3632⟩,⟨⟨Z331,Z5982,Z331,Z331⟩,⟨(R u29 Z1255 29),Z7309,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2506 113),(R Z4074 u76 76)⟩,⟨⟨Z522,Z6220,Z522,Z522⟩,⟨(R u29 Z1469 29),Z7580,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u39 Z2807 39),(R (R Z4547 u62 62) u126 126)⟩,⟨⟨Z793,Z6510,Z793,Z793⟩,(R (R Z1656 u80 80) u128 128),(R u64 (R u56 Z3272 56) 64),(R (R (R Z4935 u62 62) u76 76) u126 126)⟩⟩,⟨⟨⟨Z141,(R (R Z5557 u62 62) u126 126),Z141,Z141⟩,⟨Z1167,(R Z6934 u80 80),Z1167,Z1167⟩,Z2203,Z3708⟩,⟨⟨Z362,Z6018,Z362,Z362⟩,⟨Z1345,(R Z7405 u80 80),Z1345,Z1345⟩,(R u49 Z2524 49),Z4144⟩,⟨⟨Z579,(R Z6326 u80 80),Z579,Z579⟩,⟨(R u93 Z1493 93),Z7789,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u64 (R u56 Z2848 56) 64),(R Z4734 u76 76)⟩,⟨⟨(R Z933 u84 84),Z6578,(R Z933 u84 84),(R Z933 u84 84)⟩,(R Z1789 u36 36),Z3373,(R (R (R (R Z5045 u62 62) u76 76) u107 107) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5163 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z999 20),Z6660,(R u20 Z999 20),(R u20 Z999 20)⟩,(R u108 (R u100 Z1864 100) 108),Z3462⟩,⟨⟨Z273,(R (R Z5678 u62 62) u126 126),Z273,Z273⟩,⟨Z1201,(R Z7080 u80 80),Z1201,Z1201⟩,(R u109 Z2325 109),Z3854⟩,⟨⟨Z402,(R Z6112 u80 80),Z402,Z402⟩,⟨Z1394,(R Z7462 u80 80),Z1394,Z1394⟩,(R u113 Z2604 113),(R Z4234 u112 112)⟩,⟨⟨(R Z719 u80 80),Z6416,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1553,Z2999,(R Z4821 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5256 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),(R Z6781 u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1973,Z3566⟩,⟨⟨Z296,(R (R (R (R Z5855 u62 62) u107 107) u112 112) u126 126),Z296,Z296⟩,⟨(R u56 Z1221 56),Z7204,(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u45 (R u39 Z2393 39) 45),(R Z4031 u112 112)⟩,⟨⟨Z475,Z6156,Z475,Z475⟩,⟨(R u20 Z1418 20),Z7531,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u56 Z2750 56),(R (R Z4462 u62 62) u126 126)⟩,⟨⟨Z781,Z6470,Z781,Z781⟩,(R u93 Z1592 93),(R (R u124 Z3100 124) u128 128),(R Z4904 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5459 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1134,Z6818,Z1134,Z1134⟩,(R u39 Z2039 39),Z3641⟩,⟨⟨(R Z348 u103 103),Z5990,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1287 93),Z7321,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2510 113),(R Z4088 u76 76)⟩,⟨⟨Z550,Z6258,Z550,Z550⟩,⟨(R u29 Z1476 29),Z7618,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R Z2835 u120 120),Z4620⟩,⟨⟨Z797,Z6520,Z797,Z797⟩,(R u49 (R u1 Z1675 1) 49),(R u64 (R (R Z3287 u60 60) u62 62) 64),(R (R (R Z4977 u62 62) u76 76) u126 126)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5586 u62 62) u126 126),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1172,(R Z6941 u80 80),Z1172,Z1172⟩,(R Z2212 u44 44),Z3721⟩,⟨⟨Z367,Z6050,Z367,Z367⟩,⟨Z1350,(R Z7415 u80 80),Z1350,Z1350⟩,(R u113 Z2549 113),(R Z4164 u106 106)⟩,⟨⟨(R Z590 u44 44),Z6350,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u93 Z1498 93),Z7835,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u56 Z2852 56),(R (R Z4746 u76 76) u112 112)⟩,⟨⟨Z979,Z6586,Z979,Z979⟩,(R u100 Z1847 100),Z3393,Z5062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5185 u62 62) u112 112) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1003 20),Z6674,(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z1936,Z3467⟩,⟨⟨Z282,(R (R Z5707 u62 62) u126 126),Z282,Z282⟩,⟨(R u20 Z1206 20),Z7091,(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R u45 Z2330 45),Z3868⟩,⟨⟨Z406,Z6126,Z406,Z406⟩,⟨Z1403,Z7489,Z1403,Z1403⟩,(R u113 Z2614 113),(R (R Z4248 u62 62) u126 126)⟩,⟨⟨Z729,Z6428,Z729,Z729⟩,(R u29 Z1564 29),Z3025,(R (R Z4847 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5266 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R Z6788 u80 80),Z1108,Z1108⟩,(R u39 Z1983 39),Z3577⟩,⟨⟨Z300,Z5958,Z300,Z300⟩,⟨Z1241,Z7243,Z1241,Z1241⟩,(R u45 (R u39 Z2397 39) 45),Z4048⟩,⟨⟨(R Z506 u76 76),Z6186,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u20 Z1427 20),Z7542,(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R Z2783 u120 120),(R Z4492 u107 107)⟩,⟨⟨Z785,Z6478,Z785,Z785⟩,Z1606,(R u109 (R u93 Z3151 93) 109),(R (R Z4914 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5501 u62 62) u112 112) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,Z6834,Z1140,Z1140⟩,(R u56 Z2050 56),Z3647⟩,⟨⟨(R Z352 u103 103),Z5998,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1307,Z7348,Z1307,Z1307⟩,(R u113 Z2514 113),(R (R (R Z4114 u62 62) u76 76) u126 126)⟩,⟨⟨(R (R Z561 u76 76) u107 107),(R Z6294 u80 80),(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,⟨(R u93 Z1485 93),Z7679,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2839 u103 103),(R (R (R Z4701 u62 62) u112 112) u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6540,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u113 (R u65 Z1701 65) 113),Z3326,(R (R Z4997 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5597,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1178,Z7054,Z1178,Z1178⟩,(R u45 Z2300 45),Z3735⟩,⟨⟨Z377,Z6066,Z377,Z377⟩,⟨Z1370,(R Z7423 u80 80),Z1370,Z1370⟩,(R u113 Z2555 113),(R (R Z4182 u62 62) u126 126)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6368,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R u29 Z1502 29),(R u56 Z2856 56),Z4755⟩,⟨⟨(R Z985 u84 84),Z6606,(R Z985 u84 84),(R Z985 u84 84)⟩,(R u100 Z1851 100),Z3403,(R (R Z5100 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5220 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1007 20),Z6684,(R u20 Z1007 20),(R u20 Z1007 20)⟩,Z1948,Z3531⟩,⟨⟨Z287,(R (R (R Z5745 u62 62) u112 112) u126 126),Z287,Z287⟩,⟨(R u56 Z1211 56),Z7165,(R u56 Z1211 56),(R u56 Z1211 56)⟩,(R u45 Z2336 45),Z3884⟩,⟨⟨(R u65 Z440 65),Z6136,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,Z7496,Z1409,Z1409⟩,Z2628,Z4336⟩,⟨⟨Z768,Z6450,Z768,Z768⟩,(R u29 Z1568 29),(R u124 Z3082 124),(R Z4871 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5305 u62 62) u112 112) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1118,Z6798,Z1118,Z1118⟩,(R u39 Z1996 39),Z3613⟩,⟨⟨(R u39 Z315 39),(R Z5972 u80 80),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R Z1251 u120 120),(R Z7295 u80 80),(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R Z2457 u44 44),(R Z4056 u76 76)⟩,⟨⟨Z513,Z6204,Z513,Z513⟩,⟨(R u124 Z1446 124),Z7553,(R u124 Z1446 124),(R u124 Z1446 124)⟩,Z2787,(R Z4531 u107 107)⟩,⟨⟨Z789,Z6498,Z789,Z789⟩,Z1643,(R Z3259 u128 128),(R Z4924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5527 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1146,Z6876,Z1146,Z1146⟩,(R u45 Z2096 45),Z3675⟩,⟨⟨Z356,Z6010,Z356,Z356⟩,⟨Z1335,(R Z7398 u80 80),Z1335,Z1335⟩,(R u113 Z2518 113),Z4124⟩,⟨⟨Z567,(R Z6308 u80 80),Z567,Z567⟩,⟨(R u93 Z1489 93),Z7723,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u56 Z2844 56),(R (R Z4730 u62 62) u126 126)⟩,⟨⟨Z927,Z6552,Z927,Z927⟩,(R Z1736 u36 36),Z3339,(R Z5011 u76 76)⟩⟩,⟨⟨⟨Z244,(R (R Z5623 u62 62) u126 126),Z244,Z244⟩,⟨Z1182,Z7064,Z1182,Z1182⟩,(R u109 Z2315 109),Z3759⟩,⟨⟨Z382,Z6078,Z382,Z382⟩,⟨Z1383,(R Z7430 u80 80),Z1383,Z1383⟩,Z2575,Z4204⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6382,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u29 Z1508 29),(R u64 (R u56 Z2860 56) 64),(R (R Z4766 u62 62) u126 126)⟩,⟨⟨(R u20 Z991 20),Z6614,(R u20 Z991 20),(R u20 Z991 20)⟩,(R u108 (R u100 Z1855 100) 108),Z3433,(R Z5122 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18239 ok18239)
