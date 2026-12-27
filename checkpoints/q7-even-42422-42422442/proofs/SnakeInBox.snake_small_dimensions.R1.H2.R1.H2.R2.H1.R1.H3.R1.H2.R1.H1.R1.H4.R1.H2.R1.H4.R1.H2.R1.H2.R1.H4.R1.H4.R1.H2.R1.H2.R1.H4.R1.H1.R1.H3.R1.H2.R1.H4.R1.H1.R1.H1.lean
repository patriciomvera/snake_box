import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s38336 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 1107994370387132486) (lf 57349)) (node (lf 2751782921) (lf 1144013269854871604) (lf 130855037943876) (lf 2751782921)) (node (lf 127008023060679) (lf 11543085096) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 9371909865326282195008) (lf 7047258149) (lf 7047258149))) (node (node (lf 598025) (lf 3260771) (lf 7305577260705321746440) (lf 598025)) (node (lf 385065) (lf 15033720928) (lf 385065) (lf 385065)) (node (lf 59928820162573) (lf 1135039055815114792) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478797) (lf 698140414741495816) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7748434236364146507923) (lf 1080971123422527516) (lf 90169349013516) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 7527055294175667142684) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254343) (lf 7896017207143898185774) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507057856721) (lf 972862741193359374) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 52228882882575) (lf 783720904101576748) (lf 8707800033984021921814) (lf 52228882882575)) (node (lf 12953559197) (lf 9297933719155262193694) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 7896125296833490157620) (lf 15101304989) (lf 15101304989)) (node (lf 1040507) (lf 16845668388) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597579) (lf 3506497) (lf 1044953871208480856) (lf 1597579)) (node (lf 3154485291) (lf 900827140743299136) (lf 129756331606096) (lf 3154485291)) (node (lf 57729259986953) (lf 864790088797028392) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 9298122893429356281928) (lf 15369543845) (lf 15369543845))) (node (node (lf 5167620109) (lf 3482023) (lf 6789149491433807593480) (lf 5167620109)) (node (lf 1466419) (lf 1135024762163740739) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 7896017206044386557996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091597) (lf 1044920334828765192) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5838725143) (lf 878307491057238046) (lf 91268994875406) (lf 5838725143)) (node (lf 4362543159) (lf 9297978754052024352796) (lf 4362543159) (lf 4362543159)) (node (lf 135804653068487) (lf 7896071250339426730030) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007157) (lf 1130504671472320532) (lf 2007157) (lf 2007157))) (node (node (lf 15033680028) (lf 1008900885470511148) (lf 108862657576996) (lf 15033680028)) (node (lf 4228243487) (lf 8264952079822667284510) (lf 4228243487) (lf 4228243487)) (node (lf 1827031) (lf 9298239976024551850036) (lf 1827031) (lf 1827031)) (node (lf 1139548161054572732) (lf 1130537658029604902) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11074084997) (lf 3244363) (lf 15570526312) (lf 11074084997)) (node (lf 130303739125925) (lf 918844288233209928) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035271) (lf 900825483422728232) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 9371909871923351961676) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 3391869) (lf 107761266884616) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 1144052852273938499) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071978771065159878) (lf 8855301941074556616748) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 69826438324271) (lf 698140415009931276) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5972877333) (lf 1134996726899245086) (lf 8560117993903508357140) (lf 5972877333)) (node (lf 516123) (lf 117658213859356) (lf 516123) (lf 516123)) (node (lf 15101272265) (lf 9371864819434403758126) (lf 15101272265) (lf 15101272265)) (node (lf 69826975031351) (lf 747682760361295894) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88255274414891845003001860) (lf 900815587817930787) (lf 118758396592166) (lf 88255274414891845003001860)) (node (lf 12953575609) (lf 8265006123018195828766) (lf 12953575609) (lf 12953575609)) (node (lf 123709890961617) (lf 8855355989767643299894) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326211) (lf 1130537659237564472) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617434119) (lf 3359067) (lf 5534653800828964536328) (lf 2617434119)) (node (lf 25841409253391) (lf 963882476215304259) (lf 25841409253391) (lf 25841409253391)) (node (lf 7969930299079227113608) (lf 963882476215304232) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145191) (lf 8855446079352376918102) (lf 16175145191) (lf 16175145191))) (node (node (lf 5435940873) (lf 774708756574732316) (lf 127552476479496) (lf 5435940873)) (node (lf 9002857885867424759956) (lf 963856087935942684) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206733) (lf 138550008840236) (lf 15101206733) (lf 15101206733)) (node (lf 16040911023) (lf 1071941932861472780) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302683) (lf 109962102112296) (lf 9076536757075279380502) (lf 1302683)) (node (lf 2056363) (lf 918821190502776862) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 7527091336166825705524) (lf 1826971) (lf 1826971)) (node (lf 16577896633) (lf 10403102742) (lf 16577896633) (lf 16577896633))) (node (node (lf 88859811120682653817520134) (lf 1135002771931029550) (lf 7674737355146901635140) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 139648580960286) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 109964048269376) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 1107993270875504708) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 972891879123910736) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 918841538581725238) (lf 114362497499206) (lf 57727112241161)) (node (lf 127008023044231) (lf 1144008871808172072) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564549) (lf 9372081002112122585152) (lf 7852564549) (lf 7852564549))) (node (node (lf 109960357789828) (lf 3211625) (lf 6051207670890045292552) (lf 109960357789828)) (node (lf 925743) (lf 16107044931) (lf 925743) (lf 925743)) (node (lf 100344827939109294114947084) (lf 6715398563727063498796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 747682759421771784) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 29139004465157) (lf 1144021518205829148) (lf 107761535320076) (lf 29139004465157)) (node (lf 105015642742935) (lf 9297942725255005323292) (lf 105015642742935) (lf 105015642742935)) (node (lf 103366625961301253300994070) (lf 9371756733043346669614) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507124990160) (lf 1062934733740933134) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10551960982613777399822) (lf 864785697394393132) (lf 127553416003606) (lf 10551960982613777399822)) (node (lf 16980091061) (lf 7379481342685233922078) (lf 16980091061) (lf 16980091061)) (node (lf 1135030266232406172) (lf 9371864822732938641460) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2056427) (lf 1130511269750145062) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1089541) (lf 3195205) (lf 1071975468972752984) (lf 1089541)) (node (lf 15772000427) (lf 13087801408) (lf 127557845188696) (lf 15772000427)) (node (lf 57730333745221) (lf 963869282075574312) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 9371954905720602493000) (lf 7986815079) (lf 7986815079))) (node (node (lf 112710479093899) (lf 3277173) (lf 91268592222216) (lf 112710479093899)) (node (lf 16308936883) (lf 1144031966183538774) (lf 16308936883) (lf 16308936883)) (node (lf 16040730827) (lf 9371756731943835041836) (lf 16040730827) (lf 16040730827)) (node (lf 139104127590573) (lf 1071941932593037320) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118208171532435) (lf 918821190502998046) (lf 107761669537806) (lf 118208171532435)) (node (lf 3825639465) (lf 7896071240443822080028) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571222) (lf 7527172397661583638574) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1675407238955417652) (lf 1130517865612050452) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 15033958556) (lf 1135001675037114412) (lf 9003056033251550101540) (lf 15033958556)) (node (lf 12953575599) (lf 7084369466302363254814) (lf 12953575599) (lf 12953575599)) (node (lf 1826975) (lf 105565330604086) (lf 1826975) (lf 1826975)) (node (lf 14093884496544902398014) (lf 1130511270958104632) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221601413) (lf 3539277) (lf 1099008061853302892) (lf 13221601413)) (node (lf 846771849111306380) (lf 963880282359513160) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595147913) (lf 1008911876090232872) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 9372026965513663807564) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938911371) (lf 3539325) (lf 108860778528776) (lf 96217938911371)) (node (lf 99517816152213) (lf 7526983236581629083676) (lf 99517816152213) (lf 99517816152213)) (node (lf 1071978771065127054) (lf 8265042159511796252716) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 140203907735787) (lf 828747552983023628) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3825377289) (lf 1144001175226966046) (lf 8560172037099036901396) (lf 3825377289)) (node (lf 1548467) (lf 139648446742556) (lf 1548467) (lf 1548467)) (node (lf 761883) (lf 138550143057966) (lf 761883) (lf 761883)) (node (lf 16577880247) (lf 882790749182656534) (lf 16577880247) (lf 16577880247))) (node (node (lf 125905692565637) (lf 11677319203) (lf 134151559610406) (lf 125905692565637)) (node (lf 581699) (lf 7896107270340352737310) (lf 581699) (lf 581699)) (node (lf 1013431976714764496) (lf 131953610063926) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3514795) (lf 1130512371275055172) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3539291) (lf 76974940848136) (lf 10134560903)) (node (lf 131403384938639) (lf 1080976068271767587) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443753096) (lf 14362001448) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241481) (lf 9372081014206750490710) (lf 15638241481) (lf 15638241481))) (node (node (lf 663565) (lf 878297595318222876) (lf 135249057988616) (lf 663565)) (node (lf 1499191) (lf 6641602571436743295004) (lf 1499191) (lf 1499191)) (node (lf 16175079633) (lf 9298122878036193493036) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946281) (lf 10403020812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10478020865789331144716) (lf 1335336) (lf 91269531746326) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 1080950779504033822) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 9297978767246163886132) (lf 2056395) (lf 2056395)) (node (lf 16443580633) (lf 882795697320525860) (lf 16443580633) (lf 16443580633))) (node (node (lf 127005338427527) (lf 819754099167117364) (lf 7969930296323065118788) (lf 127005338427527)) (node (lf 918844288368394372) (lf 9371909846634584522782) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892547) (lf 8265060184905422045248) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 13154345028) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1062963871671484496) (lf 1335429)) (node (lf 31338833158153) (lf 963870386754863158) (lf 129755660517446) (lf 31338833158153)) (node (lf 48933166964805) (lf 900815587817930792) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 8855355999663247949896) (lf 16443580645) (lf 16443580645))) (node (node (lf 13422895236) (lf 3244397) (lf 7674521149379438624776) (lf 13422895236)) (node (lf 532525) (lf 16913031292) (lf 532525) (lf 532525)) (node (lf 114912724033677) (lf 7895990184446622285868) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873101) (lf 882790748243132424) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 85771907383428) (lf 774706001822973982) (lf 118756651761676) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 98966515908636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 7896026214343152943150) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896979) (lf 1130537656418992142) (lf 7986896979) (lf 7986896979))) (node (node (lf 14966579351) (lf 918828892922937388) (lf 6789149506826970382372) (lf 14966579351)) (node (lf 1564735) (lf 8264925058224903012382) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 138550545711156) (lf 6510338079) (lf 6510338079)) (node (lf 14020088513050675347548) (lf 972868789379727398) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 14496522328) (lf 4630585349)) (node (lf 1417261) (lf 1008913531800387648) (lf 135255500439656) (lf 1417261)) (node (lf 48933703852041) (lf 1144013269854748712) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927751) (lf 117661435084876) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835717) (lf 3228023) (lf 8560117987306438590472) (lf 112711552835717)) (node (lf 8929043885775664726162) (lf 1144037461594194016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027382927) (lf 7896026213243641315372) (lf 14027382927) (lf 14027382927)) (node (lf 9298240007368016167084) (lf 1107970729612066824) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118209782145159) (lf 13087522846) (lf 130851414065166) (lf 118209782145159)) (node (lf 12953526455) (lf 7896107269240841109532) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 8855337970971087274030) (lf 1777753) (lf 1777753)) (node (lf 16443662517) (lf 1062934734143586324) (lf 16443662517) (lf 16443662517))) (node (node (lf 417827) (lf 1144021519279570988) (lf 8560118003799113007142) (lf 417827)) (node (lf 12819292319) (lf 7896026205547059920926) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 9298023804341949300790) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443678910) (lf 972878684984377400) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 7231862348606289805445) (lf 3195219) (lf 1130538762373087342) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 1135017065582231619) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906181) (lf 918844280247222312) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 138552827412566) (lf 1908841) (lf 1908841))) (node (node (lf 10671480967) (lf 3441023) (lf 8781587002582412951560) (lf 10671480967)) (node (lf 134702859493557) (lf 9297870667660967264284) (lf 134702859493557) (lf 134702859493557)) (node (lf 62128917192781) (lf 7896125292435443646508) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 936833944040112140) (lf 16175194343) (lf 16175194343))) (node (node (lf 1261038683465875464) (lf 95668450738216) (lf 7969930269934786052116) (lf 1261038683465875464)) (node (lf 1564851) (lf 9298167905236374257692) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 9298122879135705120814) (lf 1827037) (lf 1827037)) (node (lf 16577781975) (lf 1130517865746268182) (lf 16577781975) (lf 16577781975))) (node (node (lf 1026915284114751620) (lf 963865988708352046) (lf 107764488110136) (lf 1026915284114751620)) (node (lf 1630403) (lf 7896125284738862252062) (lf 1630403) (lf 1630403)) (node (lf 843843) (lf 8855401025763917086774) (lf 843843) (lf 843843)) (node (lf 3457297) (lf 1130522266879852612) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 7674485120582419595272) (lf 11208351879)) (node (lf 1071952929991475342) (lf 1135019264605519939) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15772262603) (lf 17046683688) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 9372081028500401651824) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422740499) (lf 918820090991370268) (lf 5534689831825006821388) (lf 3422740499)) (node (lf 65424633159703) (lf 7527046286976412385308) (lf 65424633159703) (lf 65424633159703)) (node (lf 132506252353737) (lf 9371954890327439704108) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211049) (lf 698140415144149006) (lf 7584211049) (lf 7584211049))) (node (node (lf 10537312397) (lf 123156241842216) (lf 7674728322658879438870) (lf 10537312397)) (node (lf 4094074925) (lf 6641602572536254922782) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 8265006135112823734324) (lf 6510321741) (lf 6510321741)) (node (lf 135256306680024) (lf 972867689868099620) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1035923583015338118) (lf 918833290969448500) (lf 114362363281476) (lf 1035923583015338118)) (node (lf 1630279) (lf 9372026940224896368670) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 117660629778496) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 972886377069330459) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1130537660848177232) (lf 1335431)) (node (lf 7046897705) (lf 1135014320695902262) (lf 118761215164496) (lf 7046897705)) (node (lf 57729796874311) (lf 1080959575597105192) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 131954818023496) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 3244399) (lf 6125057697579801018376) (lf 11476787339)) (node (lf 7583834153) (lf 1008923970718318659) (lf 7583834153) (lf 7583834153)) (node (lf 130305886822541) (lf 9371729710346070769708) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 936833943771676680) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 98966516703364) (lf 878297595452440606) (lf 6124994650483552600078) (lf 98966516703364)) (node (lf 1515577) (lf 9297969746852769595420) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 9371765740242601426990) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880275) (lf 1130493676355878932) (lf 16577880275) (lf 16577880275))) (node (node (lf 15100797085) (lf 13087637548) (lf 91270471270436) (lf 15100797085)) (node (lf 8523358271) (lf 7379508364282998194206) (lf 8523358271) (lf 8523358271)) (node (lf 15101321431) (lf 9298122882434240004148) (lf 15101321431) (lf 15101321431)) (node (lf 114852565098911132447113276) (lf 1062940781927301158) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 1071984265065775208) (lf 4630683653)) (node (lf 7315234853) (lf 1135012670153392192) (lf 7315234853) (lf 7315234853)) (node (lf 114912455614661) (lf 12214255656) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 139651667968076) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828891447050372) (lf 3449251) (lf 7969876220142187741192) (lf 918828891447050372)) (node (lf 64325255864341) (lf 1144046257687216240) (lf 64325255864341) (lf 64325255864341)) (node (lf 13624729743) (lf 7527136367765052981292) (lf 13624729743) (lf 13624729743)) (node (lf 9298240007367613317292) (lf 698136016963354636) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 963870385950048390) (lf 1008895937332641822) (lf 6789149498030877360148) (lf 963870385950048390)) (node (lf 499763) (lf 8265060165114212745244) (lf 499763) (lf 499763)) (node (lf 6510288969) (lf 7896125293534955274286) (lf 6510288969) (lf 6510288969)) (node (lf 1135041812513980596) (lf 1130538756333289492) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1466531) (lf 878301994572759086) (lf 108862791794726) (lf 1466531)) (node (lf 17114325151) (lf 9371765731446508404766) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457315920) (lf 8265042165009354391606) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162371) (lf 1062950677531951160) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 16510050422) (lf 4764803079)) (node (lf 3154468879) (lf 13690830883) (lf 3154468879) (lf 3154468879)) (node (lf 119311039013001) (lf 1080973869248479272) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807456308923179341512744) (lf 139653010145376) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1006739465) (lf 711654507528044572) (lf 8560262102494514708488) (lf 1006739465)) (node (lf 103915996881045) (lf 810733698323644444) (lf 103915996881045) (lf 103915996881045)) (node (lf 7583965257) (lf 9371864818334892130348) (lf 7583965257) (lf 7583965257)) (node (lf 16175194287) (lf 1044920335097200652) (lf 16175194287) (lf 16175194287))) (node (node (lf 1261056277933621256) (lf 100066497314856) (lf 118757188632596) (lf 1261056277933621256)) (node (lf 1466539) (lf 783713199668396062) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 9298239972726016966702) (lf 1810587) (lf 1810587)) (node (lf 140204310192311) (lf 1062934734277804054) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30239724216359) (lf 1080959579020197934) (lf 118759604551736) (lf 30239724216359)) (node (lf 11953940561512800755778) (lf 117658348077086) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 106994141370981130044981282) (lf 9371954895824997842998) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 1130533261996294212) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 6051198663690790535176) (lf 13356032135)) (node (lf 4362461229) (lf 1144026468625399884) (lf 4362461229) (lf 4362461229)) (node (lf 15772246155) (lf 1144031961552699432) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 698136016694919176) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161191059) (lf 13087506460) (lf 7969660049559096819724) (lf 14161191059)) (node (lf 93696104703966975552176150) (lf 9297933718055750565916) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134419) (lf 6715425586424339398702) (lf 14430134419) (lf 14430134419)) (node (lf 7584161873) (lf 882790748645785614) (lf 7584161873) (lf 7584161873))) (node (node (lf 14832607389) (lf 138551552344104) (lf 8560181045397803286550) (lf 14832607389)) (node (lf 8389107757) (lf 94568603549726) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 8855337974269622157364) (lf 6241755165) (lf 6241755165)) (node (lf 135255501242552) (lf 1130533259848810532) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 31338833174565) (lf 963869287243235380) (lf 8707908145663846449220) (lf 31338833174565)) (node (lf 12027736550504384708614) (lf 819749693805658152) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876069) (lf 139650862661696) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 1062958374113345606) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 13288824902) (lf 286725)) (node (lf 7046766631) (lf 900819991971561526) (lf 7969930297422576746566) (lf 7046766631)) (node (lf 118210990497927) (lf 963864884028997672) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852630117) (lf 8855446067257749012544) (lf 7852630117) (lf 7852630117))) (node (node (lf 4899282953) (lf 3309923) (lf 7674512142180183867400) (lf 4899282953)) (node (lf 7583686697) (lf 15033172035) (lf 7583686697) (lf 7583686697)) (node (lf 59928551661581) (lf 1144046255204073512) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478765) (lf 1130485978969063432) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1220629) (lf 1134992876326379548) (lf 91268860657676) (lf 1220629)) (node (lf 135802102669479) (lf 95667980976156) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 8264952088618760306734) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919587536) (lf 1130522263255973902) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10551816850382935736334) (lf 878297596391964716) (lf 114359276273686) (lf 10551816850382935736334)) (node (lf 16980123837) (lf 9371720695450234617886) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 8265060178308352278580) (lf 16980353229) (lf 16980353229)) (node (lf 2072827) (lf 828753601303609382) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335443) (lf 3522881) (lf 1130531064315183192) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 918841539252813888) (lf 134154378182736) (lf 90068884478223274941366282)) (node (lf 48933703852101) (lf 900818886352863272) (lf 48933703852101) (lf 48933703852101)) (node (lf 9003074085041038983332) (lf 9371909869724328706120) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5167751181) (lf 3178869) (lf 7674593206973476683784) (lf 5167751181)) (node (lf 3691421747) (lf 1135024766928781398) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 8264952087519248678956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091565) (lf 1130531058946473992) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5838921751) (lf 900806791725080606) (lf 7674674275065304383502) (lf 5838921751)) (node (lf 3825655849) (lf 9371765730346996776988) (lf 3825655849) (lf 3825655849)) (node (lf 135804116066455) (lf 8265006131814288850990) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329415221) (lf 882790749048438804) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 123158188507292) (lf 1008913530458210348) (lf 114360215797796) (lf 123158188507292)) (node (lf 8523341871) (lf 8855247890182446678046) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 9372026952319524274228) (lf 17114587351) (lf 17114587351)) (node (lf 1139548160517701820) (lf 1130538757541249062) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13221568645) (lf 3391821) (lf 16846225512) (lf 13221568645)) (node (lf 130303739125901) (lf 13423108168) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614601) (lf 918839882200645672) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 9298167931624653324364) (lf 16577847527) (lf 16577847527))) (node (node (lf 2080497675) (lf 3416479) (lf 7674737322161552801800) (lf 2080497675)) (node (lf 101716973740197) (lf 1144052856904466556) (lf 101716973740197) (lf 101716973740197)) (node (lf 999913480043151502) (lf 9371810775139363586092) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 69826438291503) (lf 738675560435449868) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3825393673) (lf 1134993975838007326) (lf 101165002326036) (lf 3825393673)) (node (lf 1007679) (lf 123155772080156) (lf 1007679) (lf 1007679)) (node (lf 123159866687688) (lf 117659421818926) (lf 123159866687688) (lf 123159866687688)) (node (lf 13798700558169410289718) (lf 1130494776001740822) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 88255274414894044026257412) (lf 900827139535339566) (lf 9003056034351061729318) (lf 88255274414894044026257412)) (node (lf 12953559225) (lf 8855301933377975222302) (lf 12953559225) (lf 12953559225)) (node (lf 15101305049) (lf 9298077847537477845046) (lf 15101305049) (lf 15101305049)) (node (lf 3350935) (lf 1130538758749208632) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3391835) (lf 6789032397843495747592) (lf 4764917767)) (node (lf 61026049810471) (lf 963882483530252364) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560226109437932765320) (lf 1080976068271767592) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404873) (lf 9371954913417183887446) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 663567) (lf 878296495806578716) (lf 129751499767816) (lf 663567)) (node (lf 9002839869819446395028) (lf 1008892084880736284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16174948557) (lf 139649520484396) (lf 16174948557) (lf 16174948557)) (node (lf 17114718383) (lf 1130534357749841932) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269907) (lf 109964249595944) (lf 90170020102166) (lf 1269907)) (node (lf 2056347) (lf 10603528222) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 100067638165556) (lf 1728715) (lf 1728715)) (node (lf 16577798361) (lf 16845553686) (lf 16577798361) (lf 16577798361))) (node (node (lf 88859811120685952352403462) (lf 1135014320159031342) (lf 7969885260326791331908) (lf 88859811120685952352403462)) (node (lf 112713432342661) (lf 8265105202209998159902) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 8855337980866691924032) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 1130538759554515012) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 1130522267685158992) (lf 1106053)) (node (lf 3825541157) (lf 12215148598) (lf 8560262136579375169606) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 810743593928343592) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 112163608428616) (lf 7852564517) (lf 7852564517))) (node (node (lf 109960357789828) (lf 3309929) (lf 6789077433839769534472) (lf 109960357789828)) (node (lf 4362444841) (lf 16107724912) (lf 4362444841) (lf 4362444841)) (node (lf 114912724082885) (lf 7084333445201925619756) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 1130494775062216712) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516339626131) (lf 89620801191966) (lf 7969930265536739541004) (lf 99516339626131)) (node (lf 135801968320663) (lf 9371729701549977747484) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 7084369475098456277038) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507124957392) (lf 1130533258372415502) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 86441664369572064459407374) (lf 878307491996762156) (lf 129752439291926) (lf 86441664369572064459407374)) (node (lf 12684992669) (lf 7527055295275178770462) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 117659824472116) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 891803996086911014) (lf 2072701) (lf 2072701)))) (node (node (node (lf 872488965) (lf 3227973) (lf 1130537661385048152) (lf 872488965)) (node (lf 11745452171) (lf 963875879145463872) (lf 129756868477016) (lf 11745452171)) (node (lf 48933166948361) (lf 1008905279020367912) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 9298239987019668127816) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552835723) (lf 3309941) (lf 7231952413996934955016) (lf 112711552835723)) (node (lf 12282388627) (lf 1080987066810892384) (lf 12282388627) (lf 12282388627)) (node (lf 14027415695) (lf 7084369473998944649260) (lf 14027415695) (lf 14027415695)) (node (lf 130307497500845) (lf 1130534357481406472) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615985488007) (lf 918841536971112478) (lf 7969930266636251168782) (lf 100615985488007)) (node (lf 4362543145) (lf 8265006121918684200988) (lf 4362543145) (lf 4362543145)) (node (lf 9076770979996205891734) (lf 109962840309806) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1675403390463279156) (lf 1130522263658627092) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 303139) (lf 1135014320024813612) (lf 127554355527716) (lf 303139)) (node (lf 12953575583) (lf 7379517371482252951582) (lf 12953575583) (lf 12953575583)) (node (lf 17114587295) (lf 7896071254737473241142) (lf 17114587295) (lf 17114587295)) (node (lf 14093884496544365527102) (lf 891813891691561016) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11074183301) (lf 3178833) (lf 1130537662727225452) (lf 11074183301)) (node (lf 1062952877763674276) (lf 963880284506996808) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119311039013061) (lf 1080969471201902632) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781927) (lf 9372081008709192351820) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671480971) (lf 3359103) (lf 7969930263337716285448) (lf 10671480971)) (node (lf 134702322573461) (lf 86871887822876) (lf 134702322573461) (lf 134702322573461)) (node (lf 1071978770662473870) (lf 9298059827641410191404) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194347) (lf 882790748511567884) (lf 16175194347) (lf 16175194347))) (node (node (lf 5972860937) (lf 1144021518340046878) (lf 7674737328758622568468) (lf 5972860937)) (node (lf 1548459) (lf 8855401011470265925660) (lf 1548459) (lf 1548459)) (node (lf 778315) (lf 139649654702126) (lf 778315) (lf 778315)) (node (lf 17114783975) (lf 1130511268676403222) (lf 17114783975) (lf 17114783975))) (node (node (lf 125906229436549) (lf 11678277678) (lf 7305793459875714990136) (lf 125906229436549)) (node (lf 614467) (lf 8855337962174994251806) (lf 614467) (lf 614467)) (node (lf 843877) (lf 138550679928886) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 936856485035114564) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 5460875831733246869512) (lf 11208302727)) (node (lf 131404458745999) (lf 1080976068271767619) (lf 131404458745999) (lf 131404458745999)) (node (lf 1663051) (lf 15033172008) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 9298240000213807661152) (lf 16175145161) (lf 16175145161))) (node (node (lf 663561) (lf 878301993364799516) (lf 7674485122781442850828) (lf 663561)) (node (lf 31339772698647) (lf 6715389547731715719196) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085556937) (lf 9371909854331165917228) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946257) (lf 16845471756) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10478164980977407000588) (lf 548904) (lf 7305739397988488773654) (lf 10478164980977407000588)) (node (lf 4362575917) (lf 1134993975837786142) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 9371765743541136310324) (lf 1663131) (lf 1663131)) (node (lf 16443580601) (lf 1130511269615927332) (lf 16443580601) (lf 16443580601))) (node (node (lf 127005875298439) (lf 864790095440904244) (lf 8560226106682844512324) (lf 127005875298439)) (node (lf 8412634141899923931268) (lf 9298167906335885885470) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 8855355995265201438784) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 16845930564) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1130533262801600592) (lf 1597573)) (node (lf 57728185999397) (lf 1008906383028650038) (lf 134153707094086) (lf 57728185999397)) (node (lf 57729259987013) (lf 11677319208) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 9371864833728054919240) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3309933) (lf 7969669054559328321544) (lf 1006739467)) (node (lf 7583834157) (lf 17046986878) (lf 7583834157) (lf 7583834157)) (node (lf 130306960662733) (lf 8264925065921484406828) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057873069) (lf 1130511267736879112) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 98966516703378) (lf 878296495940796446) (lf 127552744914956) (lf 98966516703378)) (node (lf 9076626847213796245654) (lf 7896017197248293535772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881991) (lf 8264961095818015064110) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896691) (lf 10403037198) (lf 16577896691) (lf 16577896691))) (node (node (lf 12819095695) (lf 918841537910636588) (lf 7969741127546529169444) (lf 12819095695)) (node (lf 4362592311) (lf 8855220868584682405918) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 139650057355316) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050675347516) (lf 1130522264866586662) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 16846094424) (lf 2483134469)) (node (lf 3020251173) (lf 1080969474624847936) (lf 134156257230956) (lf 3020251173)) (node (lf 57729796874249) (lf 864791188308672552) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 123158993305676) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552966797) (lf 3252619) (lf 101164197019656) (lf 112711552966797)) (node (lf 1482805) (lf 1135039058432458864) (lf 1482805) (lf 1482805)) (node (lf 16040845521) (lf 8264961094718503436332) (lf 16040845521) (lf 16040845521)) (node (lf 8855504637150434525356) (lf 1130538755527983112) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 819742003734659206) (lf 963859941058854942) (lf 7231799298206673846292) (lf 819742003734659206)) (node (lf 12953526453) (lf 9371846795140289593372) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348809) (lf 9298059828740921819182) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549861) (lf 1130533258775068692) (lf 16980549861) (lf 16980549861))) (node (node (lf 1351843) (lf 810743593928343587) (lf 101166210285606) (lf 1351843)) (node (lf 17114325175) (lf 8264961087021922041886) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 9371810780636921724982) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443547838) (lf 1130522266074546232) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1105927) (lf 3277139) (lf 16846274670) (lf 1105927)) (node (lf 1062952877763625100) (lf 1135017070347386952) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119310502109321) (lf 13422362664) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129453998121) (lf 139652339056726) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11745222791) (lf 3506559) (lf 9002947931467330224136) (lf 11745222791)) (node (lf 101716973625493) (lf 9371657643955939688476) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223437) (lf 8265060173910305767468) (lf 6510223437) (lf 6510223437)) (node (lf 132507192058031) (lf 1130517865075179532) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1261056275651919880) (lf 107214061027368) (lf 8560226080294565445652) (lf 1261056275651919880)) (node (lf 1564843) (lf 9298239962830412316700) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 9371909855430677545006) (lf 1810643) (lf 1810643)) (node (lf 16577781943) (lf 1130522263792844822) (lf 16577781943) (lf 16577781943))) (node (node (lf 1026919682161262724) (lf 963865983540813870) (lf 108863999754296) (lf 1026919682161262724)) (node (lf 1663171) (lf 8855355976573503766558) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 9298122883533751631926) (lf 942187) (lf 942187)) (node (lf 3408153) (lf 1044942876092203076) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 7969633025762309292040) (lf 13355835527)) (node (lf 1071961176664260750) (lf 1135019269370642508) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13758980235) (lf 1008923970718318632) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 2056219) (lf 15906726091) (lf 15906726091))) (node (node (lf 5570224147) (lf 918841536836894748) (lf 6051198665889813790732) (lf 5570224147)) (node (lf 93694038668630720082395158) (lf 94568469331996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1080987069898653896) (lf 9298239971626505338924) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695761) (lf 738675560569667598) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12684861589) (lf 123158389325864) (lf 8560172038198548529174) (lf 12684861589)) (node (lf 4094074909) (lf 6715389548831227346974) (lf 4094074909) (lf 4094074909)) (node (lf 8389402717) (lf 8855301945472603127860) (lf 8389402717) (lf 8389402717)) (node (lf 135256306679992) (lf 1044925283906158628) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1035927981061849222) (lf 12080930868) (lf 8560262135479863541828) (lf 1035927981061849222)) (node (lf 12027736550504451858498) (lf 9372080983420424912926) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990851) (lf 123158187999296) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 972886381565771846) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1130538760359821392) (lf 1597575)) (node (lf 7046766601) (lf 1144014371850010678) (lf 8707908152260916215888) (lf 7046766601)) (node (lf 44535120453641) (lf 1135002771930857512) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 138551887888456) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 6789140484234552836104) (lf 7453250302387237781643)) (node (lf 925737) (lf 1080981565829988419) (lf 925737) (lf 925737)) (node (lf 8707854109071898132676) (lf 7379508371979579588652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091621) (lf 1130517864806744072) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1237015) (lf 810737553727979550) (lf 82472901722126) (lf 1237015)) (node (lf 35737953558581) (lf 7527091322972686172188) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415255) (lf 7379562416274619760686) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880243) (lf 747682760227078164) (lf 16577880243) (lf 16577880243))) (node (node (lf 15101075615) (lf 963864889196724268) (lf 8560118002699601379364) (lf 15101075615)) (node (lf 4228309039) (lf 7527082316872943042590) (lf 4228309039) (lf 4228309039)) (node (lf 1843423) (lf 9371909858729212428340) (lf 1843423) (lf 1843423)) (node (lf 139104664527037) (lf 1130533259983028262) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630814725) (lf 3408201) (lf 1130534363923857512) (lf 4630814725)) (node (lf 7315234829) (lf 1135012667535679552) (lf 7315234829) (lf 7315234829)) (node (lf 119310502125765) (lf 963870381587218472) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040927463) (lf 8265105227498765598796) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828892453707914) (lf 3187075) (lf 8560172030501967134728) (lf 918828892453707914)) (node (lf 64324987297813) (lf 1144046255204073539) (lf 64324987297813) (lf 64324987297813)) (node (lf 14966907023) (lf 105564659515436) (lf 14966907023) (lf 14966907023)) (node (lf 1957999) (lf 639588121155059724) (lf 1957999) (lf 1957999))) (node (node (lf 963870386419851398) (lf 1008893184392585246) (lf 8560036929110215540756) (lf 963870386419851398)) (node (lf 499739) (lf 8855355975473992138780) (lf 499739) (lf 499739)) (node (lf 123709622509769) (lf 8265060175009817395246) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023543) (lf 10403086356) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 864786796906020910) (lf 8560226090190170095654) (lf 1351717)) (node (lf 1581121) (lf 7527136360068471586846) (lf 1581121) (lf 1581121)) (node (lf 1585320401323098192) (lf 112162400469046) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3187075) (lf 1130533261190987832) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543626759) (lf 3473751) (lf 16846340214) (lf 1543626759)) (node (lf 3154436111) (lf 13691543628) (lf 3154436111) (lf 3154436111)) (node (lf 128107132035209) (lf 1135017065582231592) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282128667113555558440) (lf 138554572243056) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 122893) (lf 878288799225069596) (lf 118756383326216) (lf 122893)) (node (lf 134702322458773) (lf 819740897712603164) (lf 134702322458773) (lf 134702322458773)) (node (lf 7584096337) (lf 117659287601196) (lf 7584096337) (lf 7584096337)) (node (lf 17114718443) (lf 1130531059214909452) (lf 17114718443) (lf 17114718443))) (node (node (lf 237595) (lf 107214597963816) (lf 8707908119275567382548) (lf 237595)) (node (lf 1466523) (lf 810734797835272222) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 9372026949020989390894) (lf 1827027) (lf 1827027)) (node (lf 9372058511608756486326) (lf 1130533258909286422) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88858040197222780681601030) (lf 1080959575597277230) (lf 129754720993336) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 123155906297886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 9298239977124063477814) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 1071964473856475204) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 6124985639985762959368) (lf 7305658333200028598407)) (node (lf 385069) (lf 14362632278) (lf 385069) (lf 385069)) (node (lf 1679437) (lf 1080987063388209192) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 1130481580922486792) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 963877533110681628) (lf 81373255860236) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 9371720694350722990108) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309182611) (lf 7379508373079091216430) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107241) (lf 1130511268139532302) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8117414155484147122316) (lf 139648916504616) (lf 108861718052886) (lf 8117414155484147122316)) (node (lf 8389107741) (lf 7895981169550786134046) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 9298059832039456702516) (lf 8389369885) (lf 8389369885)) (node (lf 134155989614776) (lf 1071946881670430756) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 22542605918217) (lf 1080971125033140276) (lf 9076843027138708570180) (lf 22542605918217)) (node (lf 14430052551) (lf 864785690750451752) (lf 14430052551) (lf 14430052551)) (node (lf 7315726437) (lf 8265105220901695832128) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 1130533262130511942) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286727) (lf 3244337) (lf 13288562758) (lf 286727)) (node (lf 31338833174537) (lf 900827140072210486) (lf 8560226107782356140102) (lf 31338833174537)) (node (lf 15503909063) (lf 1008900880973791272) (lf 15503909063) (lf 15503909063)) (node (lf 7315693637) (lf 9298167925027583557696) (lf 7315693637) (lf 7315693637))) (node (node (lf 4899282953) (lf 3342691) (lf 8559955857719852957704) (lf 4899282953)) (node (lf 532527) (lf 15033983072) (lf 532527) (lf 532527)) (node (lf 100344827939109294114947140) (lf 1144052852273938472) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930637) (lf 738675560167014408) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 29139004465171) (lf 1135014318951071772) (lf 7674674273965792755724) (lf 29139004465171)) (node (lf 100617327796375) (lf 7895990175650529263644) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254295) (lf 8855247898978539700270) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507124990184) (lf 1044920335231418382) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10551960965571011592206) (lf 810742501865848876) (lf 118757322850326) (lf 10551960965571011592206)) (node (lf 12685058221) (lf 6715398556030482104350) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 8855355988668131672116) (lf 14832738461) (lf 14832738461)) (node (lf 2089211) (lf 1130504672680280102) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1062968269717995608) (lf 1597587)) (node (lf 11745468587) (lf 12886237248) (lf 135253889826896) (lf 11745468587)) (node (lf 57729796874309) (lf 918833285130780712) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 8855446071655795523656) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3195253) (lf 7969741112153366380552) (lf 42334217805837)) (node (lf 12282405043) (lf 1144031964036055126) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 8855247897879028072492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057627309) (lf 1062934733338279944) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832447049751) (lf 900827138461597726) (lf 101164599672846) (lf 47832447049751)) (node (lf 35737953542185) (lf 7527136358968959959068) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061571270) (lf 8855301942174068244526) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329300533) (lf 1130511268542185492) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 123158188507292) (lf 1080958479508570156) (lf 8560262117887677497380) (lf 123158188507292)) (node (lf 8523341855) (lf 9297969747952281223198) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 9372080995515052818484) (lf 14967038111) (lf 14967038111)) (node (lf 9335178535360133824700) (lf 16845684774) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 1071986464089030764) (lf 10000375941)) (node (lf 130304812884133) (lf 13422362691) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906183) (lf 12885426216) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911047) (lf 9371954907919625748556) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154370575) (lf 3473789) (lf 7969885227341442498568) (lf 3154370575)) (node (lf 101716973740181) (lf 6346391615862070296604) (lf 101716973740181) (lf 101716973740181)) (node (lf 1071971074081079438) (lf 7527172396562072010796) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 110621361578709332567834670) (lf 747682759690207244) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5972877321) (lf 1135014319085289502) (lf 7305793440084505690132) (lf 5972877321)) (node (lf 94905178124558540946620442) (lf 131951865233436) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 123156980039726) (lf 778333) (lf 778333)) (node (lf 17114783987) (lf 828747553654112278) (lf 17114783987) (lf 17114783987))) (node (node (lf 99517413499013) (lf 918829992434565166) (lf 129753513033766) (lf 99517413499013)) (node (lf 106115624304824) (lf 7527172388865490616350) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101305041) (lf 9371864823832450269238) (lf 15101305041) (lf 15101305041)) (node (lf 3416479) (lf 16845832248) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4765048839) (lf 3473755) (lf 7674476113383164837896) (lf 4765048839)) (node (lf 61026049777679) (lf 1008918477656555596) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 1135019264605519912) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257865) (lf 9298239994716249522262) (lf 15638257865) (lf 15638257865))) (node (node (lf 106505) (lf 783715955829489692) (lf 130851011411976) (lf 106505)) (node (lf 9002857884217955877012) (lf 1144000075715117084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206729) (lf 8265105209906579554348) (lf 15101206729) (lf 15101206729)) (node (lf 9372026984762366017710) (lf 1098963530625744908) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1269899) (lf 112161125400616) (lf 8560036930209727168534) (lf 1269899)) (node (lf 9224227824150015983770) (lf 963857187447570462) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 8264961099116549947444) (lf 2056403) (lf 2056403)) (node (lf 16577798329) (lf 747687708499165220) (lf 16577798329) (lf 16577798329))) (node (node (lf 100617059360903) (lf 1144009971319988270) (lf 8560181070686570725444) (lf 100617059360903)) (node (lf 125907840311429) (lf 8855401012569777553438) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925351) (lf 112163071557696) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 13153894427) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 1044949473161969744) (lf 1138821)) (node (lf 2751766537) (lf 12214362166) (lf 118760544075846) (lf 2751766537)) (node (lf 1646665) (lf 819750793317302312) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 7896125307828606435400) (lf 6778560549) (lf 6778560549))) (node (node (lf 109960357789828) (lf 3342697) (lf 7231799291609604079624) (lf 109960357789828)) (node (lf 368681) (lf 16912769148) (lf 368681) (lf 368681)) (node (lf 130305886871749) (lf 7527055302971760164908) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016382146554406048989228) (lf 828747552714588168) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339626117) (lf 107212987236382) (lf 8707800028486463782924) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 6715425576528734748700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038389123694614) (lf 7527091332868290822190) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132506990739664) (lf 1071941932995690510) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 10671546511) (lf 900827139401121836) (lf 130851950936086) (lf 10671546511)) (node (lf 16980091053) (lf 95668115193886) (lf 16980091053) (lf 16980091053)) (node (lf 6510338135) (lf 123157382692916) (lf 6510338135) (lf 6510338135)) (node (lf 68727329366109) (lf 936839992360697894) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 1130538760896692312) (lf 1409359877)) (node (lf 15772016811) (lf 1008911880586788928) (lf 134154915053656) (lf 15772016811)) (node (lf 57729259970569) (lf 1080962874132037672) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 9372026963314640552008) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049477) (lf 3342709) (lf 7305739390291907379208) (lf 95118293049477)) (node (lf 16308953267) (lf 1080987068958376032) (lf 16308953267) (lf 16308953267)) (node (lf 14966988999) (lf 7527091331768779194412) (lf 14966988999) (lf 14966988999)) (node (lf 139104127393965) (lf 1098963530357309448) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118208171532423) (lf 10940039198) (lf 114358739402766) (lf 118208171532423)) (node (lf 106115288719541) (lf 7527172387765978988572) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061472918) (lf 7896107279136445759534) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1675407238955302964) (lf 1044920335634071572) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 319523) (lf 1144008874291871788) (lf 129753378816036) (lf 319523)) (node (lf 17114341567) (lf 7527091324072197799966) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 8265006136212335362102) (lf 1843297) (lf 1843297)) (node (lf 115457101795695841518534718) (lf 936849887965347896) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 16846258284) (lf 13221666949)) (node (lf 1062944631225090188) (lf 1080973869248479299) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107132035269) (lf 1135012667535654952) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 123159664394326) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745222795) (lf 3383707) (lf 8560226073697495678984) (lf 11745222795)) (node (lf 103916265447589) (lf 7895918118056491204636) (lf 103916265447589) (lf 103916265447589)) (node (lf 1712209) (lf 9371846803936382615596) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 1130511268005314572) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5973155861) (lf 94568939094056) (lf 8560181044298291658772) (lf 5973155861)) (node (lf 1548443) (lf 9298122869240100470812) (lf 1548443) (lf 1548443)) (node (lf 680011) (lf 8265105211006091182126) (lf 680011) (lf 680011)) (node (lf 17114783959) (lf 1130512368188047382) (lf 17114783959) (lf 17114783959))) (node (node (lf 810742502000967812) (lf 11677491246) (lf 7674728341350577111096) (lf 810742502000967812)) (node (lf 680003) (lf 9298059819944828796958) (lf 680003) (lf 680003)) (node (lf 942181) (lf 139650191573046) (lf 942181) (lf 942181)) (node (lf 3383707) (lf 1130517868833275972) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 6124958618387998687240) (lf 13355786375)) (node (lf 855780147877691534) (lf 1080976073842098252) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12175328511995280900106) (lf 16107044904) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1080992019110461640) (lf 9372026976508780085344) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1225023080049508360) (lf 900805692213452828) (lf 7969633027961332547596) (lf 1225023080049508360)) (node (lf 65424767508519) (lf 7084324429206577840156) (lf 65424767508519) (lf 65424767508519)) (node (lf 132505178579145) (lf 8855446056262632734764) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211053) (lf 698139315632504846) (lf 7584211053) (lf 7584211053))) (node (node (lf 10478164998020038606868) (lf 1597480) (lf 7674674279463350894614) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 1144001175226744862) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956932425629850) (lf 7527136372163099492404) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16443449529) (lf 891802896575283236) (lf 16443449529) (lf 16443449529))) (node (node (lf 819750800901554310) (lf 900818892459933748) (lf 8707800059272789360708) (lf 819750800901554310)) (node (lf 1026930679425286276) (lf 9371954882630858309662) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990891) (lf 9298077853035035983936) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 936857584546742342) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 1071971070926241872) (lf 1138823)) (node (lf 57727112224777) (lf 1080971125167358006) (lf 8560262142076933308496) (lf 57727112224777)) (node (lf 40136939708425) (lf 963865983540641832) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 117661166649416) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3162479) (lf 8559964864919107715080) (lf 9597722763)) (node (lf 925741) (lf 17046683715) (lf 925741) (lf 925741)) (node (lf 130306155323533) (lf 8855220876281263800364) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 891797947497889800) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 98966046916740) (lf 783715955963707422) (lf 129751768203276) (lf 98966046916740)) (node (lf 9076653869361651826838) (lf 8264952078723155656732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881943) (lf 8855256906177794457646) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443662547) (lf 16845488142) (lf 16443662547) (lf 16443662547))) (node (node (lf 8191210140077751713934) (lf 11544059948) (lf 8560036937906308562980) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 9297942726354516951070) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 8265105214304626065460) (lf 6376054815) (lf 6376054815)) (node (lf 14020088513050675216444) (lf 1044926383417786406) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 1062977065811017832) (lf 4630618117)) (node (lf 7315234859) (lf 1080969471201927232) (lf 7315234859) (lf 7315234859)) (node (lf 57730333745161) (lf 900819985864507432) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 131955086458956) (lf 7986798663) (lf 7986798663))) (node (node (lf 774704907278172292) (lf 3277175) (lf 7305793433487435923464) (lf 774704907278172292)) (node (lf 31339638464533) (lf 1135039055815114819) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040730767) (lf 9297978762848117375020) (lf 16040730767) (lf 16040730767)) (node (lf 9298240007368015970476) (lf 10402988040) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 963857191810515078) (lf 963857187447791646) (lf 7674521155976508391444) (lf 963857191810515078)) (node (lf 105565532897460) (lf 112160655638556) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288983) (lf 9371846805035894243374) (lf 6510288983) (lf 6510288983)) (node (lf 16980549813) (lf 1071941933398343700) (lf 16980549813) (lf 16980549813))) (node (node (lf 1368227) (lf 810743601377476654) (lf 107763280150566) (lf 1368227)) (node (lf 12819226783) (lf 8855256897381701435422) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348696) (lf 109963377180726) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1148555359906676926) (lf 1044936279022436408) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 16375832692) (lf 1006706695)) (node (lf 1433647) (lf 1144024264971190339) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 963880277192015912) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040712) (lf 131956428636256) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11745353871) (lf 3539327) (lf 9076734907762302648328) (lf 11745353871)) (node (lf 134702591025317) (lf 774704900767809564) (lf 134702591025317) (lf 134702591025317)) (node (lf 7583965261) (lf 8855355984270085161004) (lf 7583965261) (lf 7583965261)) (node (lf 17114734831) (lf 972862741059141644) (lf 17114734831) (lf 17114734831))) (node (node (lf 1261056277933637652) (lf 98966985670696) (lf 8707800032884510294036) (lf 1261056277933637652)) (node (lf 1564827) (lf 9372026939125384740892) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 9298167915131978907694) (lf 1810635) (lf 1810635)) (node (lf 16577650871) (lf 1044920335768289302) (lf 16577650871) (lf 16577650871))) (node (node (lf 8412526040113556504708) (lf 963877534318641198) (lf 8560226100085774745656) (lf 8412526040113556504708)) (node (lf 1728707) (lf 9298077834343338311710) (lf 1728707) (lf 1728707)) (node (lf 876611) (lf 9371909859828724056118) (lf 876611) (lf 876611)) (node (lf 3424537) (lf 1130531062973005892) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 8559928836122088685576) (lf 11208417415)) (node (lf 1071961176664227982) (lf 1144026466477916236) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1925323) (lf 1080981565829988392) (lf 1925323) (lf 1925323)) (node (lf 15906726059) (lf 698134917183275016) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 10940022812) (lf 6789068428839538032652) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 7895981168451274506268) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12470512451469747699730) (lf 9372026947921477763116) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7584194665) (lf 747682759824424974) (lf 7584194665) (lf 7584194665))) (node (node (lf 14832345237) (lf 131954482479144) (lf 107762206408726) (lf 14832345237)) (node (lf 8389107765) (lf 7379472335485979164702) (lf 8389107765) (lf 8389107765)) (node (lf 6510321693) (lf 109963242962996) (lf 6510321693) (lf 6510321693)) (node (lf 135256306548920) (lf 1130531060825522212) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 8486322024707295297670) (lf 12080144436) (lf 8707836088069808390212) (lf 8486322024707295297670)) (node (lf 12027736542807803314182) (lf 783720896249823272) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990819) (lf 131954281152576) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 1044943975603830854) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 13959913552) (lf 1204363)) (node (lf 57728185999369) (lf 1144021519950659638) (lf 9076843033735778336848) (lf 57728185999369)) (node (lf 57730333745223) (lf 1144009971319816232) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 139651399532616) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3309935) (lf 8560027915313891016712) (lf 1155085)) (node (lf 925761) (lf 1080981571400237142) (lf 925761) (lf 925761)) (node (lf 8117504253868195217548) (lf 7527082324569524437036) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823949) (lf 972862740790706184) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2080563219) (lf 819744752982736926) (lf 90169483231246) (lf 2080563219)) (node (lf 31339772813353) (lf 100066027552796) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116164807) (lf 7527136368864564609070) (lf 135804116164807) (lf 135804116164807)) (node (lf 16309182643) (lf 1130494775867523092) (lf 16309182643) (lf 16309182643))) (node (node (lf 15101075613) (lf 963864884029186092) (lf 101166076067876) (lf 15101075613)) (node (lf 4228309023) (lf 98966650126366) (lf 4228309023) (lf 4228309023)) (node (lf 17114603743) (lf 9298167918430513791028) (lf 17114603743) (lf 17114603743)) (node (lf 1139548161054703836) (lf 1071947981182058534) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9463472261) (lf 3457353) (lf 1130537662458789992) (lf 9463472261)) (node (lf 59926403915789) (lf 1135014321366990912) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 1008906378532012072) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 8855401037858544992332) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 8707745983091911983112) (lf 7527046286980775231620)) (node (lf 93089501971846011145191444) (lf 1144046259834699888) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040648847) (lf 7896071249239915102252) (lf 16040648847) (lf 16040648847)) (node (lf 69826572574823) (lf 698139315498287116) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1543675913) (lf 1080950779504255006) (lf 7231952420594004721684) (lf 1543675913)) (node (lf 1007677) (lf 9298077833243826683932) (lf 1007677) (lf 1007677)) (node (lf 15101272279) (lf 8855355985369596788782) (lf 15101272279) (lf 15101272279)) (node (lf 69826975260759) (lf 16845537300) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 29140078370853) (lf 864786790463569966) (lf 114360350015526) (lf 29140078370853)) (node (lf 4362575929) (lf 105563719991326) (lf 4362575929) (lf 4362575929)) (node (lf 15101321433) (lf 7896125297933001785398) (lf 15101321433) (lf 15101321433)) (node (lf 3293443) (lf 1071957876786708536) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3490135) (lf 5239505895649074839560) (lf 2617368583)) (node (lf 7449468967) (lf 13690830915) (lf 7449468967) (lf 7449468967)) (node (lf 128107668906121) (lf 1144024264971190312) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282160193960348811304) (lf 139654083887216) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 5435940877) (lf 89620666974236) (lf 8707908112678497615880) (lf 5435940877)) (node (lf 6936804533563976614036) (lf 918820090991149084) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716473473078755400) (lf 123156845821996) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040943791) (lf 1062934733606715404) (lf 16040943791) (lf 16040943791))) (node (node (lf 253979) (lf 105564055535656) (lf 127553281785876) (lf 253979)) (node (lf 2056371) (lf 819741997224230942) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 9372080992216517935150) (lf 1827019) (lf 1827019)) (node (lf 16577896681) (lf 1071941933532561430) (lf 16577896681) (lf 16577896681))) (node (node (lf 88859811120685952419553314) (lf 1080971124630487086) (lf 130854232637496) (lf 88859811120685952419553314)) (node (lf 11953940559313576148996) (lf 131951999451166) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925349) (lf 9372080996614564446262) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 1130534361507938372) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3195235) (lf 6789068426640514777096) (lf 1122313)) (node (lf 7583686701) (lf 14362001475) (lf 7583686701) (lf 7583686701)) (node (lf 59928820162629) (lf 1135030259721961512) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 698139315229851656) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 1080953531236483100) (lf 7674521151578461880332) (lf 14161207443)) (node (lf 101717107957927) (lf 6641611578635998052380) (lf 101717107957927) (lf 101717107957927)) (node (lf 1089988771729391762) (lf 7527082325669036064814) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 132507192107217) (lf 891797947900542990) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302559) (lf 139651063988264) (lf 7969930271034297679894) (lf 1302559)) (node (lf 12953559221) (lf 8264916051025648255006) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 9371846808334429126708) (lf 15101305037) (lf 15101305037)) (node (lf 2056315) (lf 1130537657895387172) (lf 2056315) (lf 2056315))) (node (node (lf 57727112241189) (lf 1135014320561684532) (lf 127556503011396) (lf 57727112241189)) (node (lf 15503794375) (lf 900814488306286632) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 8855401031261475225664) (lf 7852597349) (lf 7852597349)) (node (lf 3260711) (lf 1071965573368102982) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 548871) (lf 3391797) (lf 16845946950) (lf 548871)) (node (lf 57728185999399) (lf 918834390481076278) (lf 8707800060372300988486) (lf 57728185999399)) (node (lf 14430036103) (lf 1080958476085461032) (lf 14430036103) (lf 14430036103)) (node (lf 7315693605) (lf 9371954901322555981888) (lf 7315693605) (lf 7315693605))) (node (node (lf 9195012228) (lf 3178857) (lf 81372987424776) (lf 9195012228)) (node (lf 7583834159) (lf 16107462768) (lf 7583834159) (lf 7583834159)) (node (lf 100344237589254090412032012) (lf 6641611587432091074604) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930605) (lf 1130493675550572552) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3557007381) (lf 1144000075715338268) (lf 101164465455116) (lf 3557007381)) (node (lf 135801968418967) (lf 8855220867485170778140) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 9297969756748374245422) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085498367919587536) (lf 1130531059349127182) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10551960982613777399830) (lf 819749701120606252) (lf 8707908120375079010326) (lf 10551960982613777399830)) (node (lf 12685058205) (lf 7084333437505344225310) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 9298077846437966217268) (lf 16980353181) (lf 16980353181)) (node (lf 2056435) (lf 882796796832153638) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 1130533263338471512) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 12885450816) (lf 8707908156658962727000) (lf 11611234443)) (node (lf 44535120437257) (lf 12080021544) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 9298167929425630068808) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049483) (lf 3228021) (lf 8560036922513145774088) (lf 95118293049483)) (node (lf 12148170899) (lf 1144031961552699459) (lf 12148170899) (lf 12148170899)) (node (lf 14027415751) (lf 9297969755648862617644) (lf 14027415751) (lf 14027415751)) (node (lf 139104127590605) (lf 1130533257969762312) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 100615985488019) (lf 918823944785068062) (lf 7674728318260832927758) (lf 100615985488019)) (node (lf 4362543157) (lf 105563585773596) (lf 4362543157) (lf 4362543157)) (node (lf 8191327264458147414166) (lf 9371810776238875213870) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1675407238955417700) (lf 936833944576983060) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 15033958558) (lf 1080971124496269356) (lf 118758262374436) (lf 15033958558)) (node (lf 12953575607) (lf 9371756724247253647390) (lf 12953575607) (lf 12953575607)) (node (lf 2089183) (lf 7527136373262611120182) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902529118) (lf 882806692436803640) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074117765) (lf 3490125) (lf 1130534364192292972) (lf 11074117765)) (node (lf 130303739076749) (lf 13423370312) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125705) (lf 963875879145439272) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911015) (lf 9298239989218691383372) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961448981879698046982) (lf 3506557) (lf 8560181037701221892104) (lf 9961448981879698046982)) (node (lf 134702591025331) (lf 6420178592157042720796) (lf 134702591025331) (lf 134702591025331)) (node (lf 1071978771065159822) (lf 109962706092076) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13503521126143666995246) (lf 1130494775330652172) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5973155863) (lf 1144003926154002462) (lf 7674728321559367811092) (lf 5973155863)) (node (lf 1564861) (lf 138548935098396) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 131953073193006) (lf 761939) (lf 761939)) (node (lf 16577880279) (lf 1130504671606538262) (lf 16577880279) (lf 16577880279))) (node (node (lf 125906229502117) (lf 918841538044854318) (lf 130853024677926) (lf 125906229502117)) (node (lf 565315) (lf 109961766567966) (lf 565315) (lf 565315)) (node (lf 15101272273) (lf 123157516910646) (lf 15101272273) (lf 15101272273)) (node (lf 3449251) (lf 891820488761327684) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 7969624018563054534664) (lf 9597689991)) (node (lf 96218744414351) (lf 1008918479804039244) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769480) (lf 1144026463994478632) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145189) (lf 9372026971011221946454) (lf 16175145189) (lf 16175145189))) (node (node (lf 5435924489) (lf 783712101566103580) (lf 134149546344456) (lf 5435924489)) (node (lf 9002857885867424645268) (lf 6420241642551826022428) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16174948553) (lf 8855401020266358947884) (lf 16174948553) (lf 16174948553)) (node (lf 1974385) (lf 1130537656284774412) (lf 1974385) (lf 1974385))) (node (node (lf 1286173) (lf 112163272884264) (lf 9076545764274534137878) (lf 1286173)) (node (lf 1548349) (lf 1008893184392364062) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 8855256909476329340980) (lf 1728667) (lf 1728667)) (node (lf 16577667257) (lf 1130504672546062372) (lf 16577667257) (lf 16577667257))) (node (node (lf 127005875364007) (lf 1144021519413788718) (lf 108864805060676) (lf 127005875364007)) (node (lf 1026932878649893058) (lf 9298122870339612098590) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990887) (lf 7896125303430559924288) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 13154607172) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1130531063778312272) (lf 1204357)) (node (lf 7046766629) (lf 13087719478) (lf 127556637229126) (lf 7046766629)) (node (lf 44535120453701) (lf 864786790262095912) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 8265060189303468556360) (lf 15906709733) (lf 15906709733))) (node (node (lf 13422895238) (lf 3178861) (lf 7305586267904576503816) (lf 13422895238)) (node (lf 7583670313) (lf 16912449603) (lf 7583670313) (lf 7583670313)) (node (lf 130306155323589) (lf 95669054717996) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091627) (lf 1130504670667014152) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 810733704834072708) (lf 774708756708950046) (lf 114358605185036) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 7527082315773431414812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 100067235512366) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913395) (lf 1130534357884059662) (lf 7986913395) (lf 7986913395))) (node (node (lf 12819095703) (lf 918828887084204067) (lf 134150485868566) (lf 12819095703)) (node (lf 16980091037) (lf 7895990176750040891422) (lf 16980091037) (lf 16980091037)) (node (lf 8523620447) (lf 131953475846196) (lf 8523620447) (lf 8523620447)) (node (lf 68727329366077) (lf 1130517866820010022) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 14496784472) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 1008911876090257472) (lf 129757942218856) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 1135006070465789992) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986864231) (lf 9372081006510169096264) (lf 7986864231) (lf 7986864231))) (node (node (lf 112710479093893) (lf 3211639) (lf 7674674271766769500168) (lf 112710479093893)) (node (lf 16308920467) (lf 1135030262339436640) (lf 16308920467) (lf 16308920467)) (node (lf 16040730823) (lf 100067101294636) (lf 16040730823) (lf 16040730823)) (node (lf 9298240007368016167116) (lf 1130537656016338952) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118209782210711) (lf 10603749406) (lf 118756785979406) (lf 118209782210711)) (node (lf 12416639157) (lf 109961632350236) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 8265042160611307880494) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549875) (lf 1130531059751780372) (lf 16980549875) (lf 16980549875))) (node (node (lf 352291) (lf 1144008871808360492) (lf 130852890460196) (lf 352291)) (node (lf 12819292335) (lf 100066161770526) (lf 12819292335) (lf 12819292335)) (node (lf 53332555800657) (lf 8855301946572114755638) (lf 53332555800657) (lf 53332555800657)) (node (lf 1148555360443678942) (lf 1130517868027969592) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221798021) (lf 3244369) (lf 1130537662861443182) (lf 13221798021)) (node (lf 1062952877763674252) (lf 1080973874818842696) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912455598217) (lf 1144019866924613672) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 131955757547606) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911367) (lf 3408255) (lf 8707800026287440527368) (lf 96217938911367)) (node (lf 103916265447573) (lf 8855148809891132719132) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436448841) (lf 112161729380396) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735783) (lf 891797947766325260) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5973155849) (lf 107213926793256) (lf 108861583835156) (lf 5973155849)) (node (lf 2056381) (lf 9371909845535072895004) (lf 2056381) (lf 2056381)) (node (lf 104576584825608356753915930) (lf 8855401021365870575662) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783927) (lf 936833944711200790) (lf 17114783927) (lf 17114783927))) (node (node (lf 1026919682631049378) (lf 13087653934) (lf 8560172056890246201400) (lf 1026919682631049378)) (node (lf 1614019) (lf 112160789856286) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 8265105215404137693238) (lf 876647) (lf 876647)) (node (lf 3162383) (lf 972885282054144068) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134610055) (lf 3408225) (lf 6789041405042750504968) (lf 10134610055)) (node (lf 1071961176664260774) (lf 1135019267223158860) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1679563) (lf 16912449576) (lf 1679563) (lf 1679563)) (node (lf 7449976939) (lf 9372081019704308629600) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 900827138327379996) (lf 78074720927756) (lf 1204243)) (node (lf 65424767508503) (lf 7379472334386467536924) (lf 65424767508503) (lf 65424767508503)) (node (lf 132506252353741) (lf 9298167914032467279916) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 1130484879860072462) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10478164998020038606860) (lf 117660831105064) (lf 101165136543766) (lf 10478164998020038606860)) (node (lf 8389140541) (lf 6420241643651337650206) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 105565196386356) (lf 1810525) (lf 1810525)) (node (lf 15638143161) (lf 1130512369127571492) (lf 15638143161) (lf 15638143161))) (node (node (lf 1035927981531652258) (lf 918833285130780707) (lf 9076734940747651481668) (lf 1035927981531652258)) (node (lf 1026932878448541828) (lf 9298239963929923944478) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925315) (lf 9371864829330008408128) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 1130517868967493702) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1130534362313244752) (lf 1204359)) (node (lf 3825541129) (lf 1135007172595253302) (lf 8707836094666878156880) (lf 3825541129)) (node (lf 48933703852103) (lf 1008901980485435432) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443613413) (lf 123158724870216) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 3211631) (lf 82472499068936) (lf 11476770955)) (node (lf 532521) (lf 17047249022) (lf 532521) (lf 532521)) (node (lf 130306960629957) (lf 9297942734051098345516) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 1130512367248523272) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 810733704834072708) (lf 783713201077731358) (lf 134149814779916) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 8855247889082935050268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 9297978763947629002798) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662515) (lf 1130485979774369812) (lf 16443662515) (lf 16443662515))) (node (node (lf 12953313437) (lf 11543273516) (lf 9002758795676143108132) (lf 12953313437)) (node (lf 4362592287) (lf 6715425577628246376478) (lf 4362592287) (lf 4362592287)) (node (lf 8523603999) (lf 8855401024664405458996) (lf 8523603999) (lf 8523603999)) (node (lf 14020088513050138345532) (lf 1130531060959739942) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 1130533264412213352) (lf 2483200005)) (node (lf 3020201997) (lf 1080971125838446656) (lf 3020201997) (lf 3020201997)) (node (lf 99135164195684672269221896) (lf 918834384642424872) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986798631) (lf 138552156323916) (lf 7986798631) (lf 7986798631))) (node (node (lf 918820095354028164) (lf 3342711) (lf 7674728314962298044424) (lf 918820095354028164)) (node (lf 64325255864357) (lf 1135039060579942512) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040681671) (lf 9371765739143089799212) (lf 16040681671) (lf 16040681671)) (node (lf 9298226494919463764140) (lf 16845438984) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 963870386419851410) (lf 963877533244899358) (lf 82473304375316) (lf 963870386419851410)) (node (lf 516157) (lf 7896125283639350624284) (lf 516157) (lf 516157)) (node (lf 5973401673) (lf 112161863598126) (lf 5973401673) (lf 5973401673)) (node (lf 16443547829) (lf 1130537656821645332) (lf 16443547829) (lf 16443547829))) (node (node (lf 1400995) (lf 819750800632234030) (lf 7674737338654227218470) (lf 1400995)) (node (lf 17114325167) (lf 9297978755151535980574) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457348688) (lf 7896107283534492270646) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9408965512754617893054) (lf 1130531062167699512) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617319431) (lf 3408215) (lf 16846323828) (lf 2617319431)) (node (lf 3154468903) (lf 1144024269602144328) (lf 3154468903) (lf 3154468903)) (node (lf 128107668971721) (lf 1008916274136809512) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282160193960349040680) (lf 138553498501216) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 783713206178758790) (lf 131954482479139) (lf 114358336749576) (lf 783713206178758790)) (node (lf 134702591025301) (lf 783712100156768284) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223433) (lf 9298077842039919706156) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735727) (lf 1130522263121756172) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1261056277933637640) (lf 107214463729704) (lf 114359142055956) (lf 1261056277933637640)) (node (lf 2056383) (lf 774706000279437342) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 9371954891426951331886) (lf 2056413) (lf 2056413)) (node (lf 135805995245751) (lf 1130531059885998102) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1368103) (lf 1008901984982138926) (lf 114361557975096) (lf 1368103)) (node (lf 1613893) (lf 9371864810638310735902) (lf 1613893) (lf 1613893)) (node (lf 942147) (lf 9298167919530025418806) (lf 942147) (lf 942147)) (node (lf 3375389) (lf 1062957274601717828) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 78074452492296) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 1144026463994478659) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663115) (lf 1135024762163740712) (lf 1663115) (lf 1663115)) (node (lf 16040943819) (lf 1130480481410842632) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 10469531676) (lf 7674512144379207122956) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 8855211860285916020764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309215443) (lf 9372080991117006307372) (lf 16309215443) (lf 16309215443)) (node (lf 7584194641) (lf 1130494775464869902) (lf 7584194641) (lf 7584194641))) (node (node (lf 14832345229) (lf 138549404860456) (lf 7674737329858134196246) (lf 14832345229)) (node (lf 4094009373) (lf 7527046288075924013086) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 8265042163909842763828) (lf 8389369933) (lf 8389369933)) (node (lf 1108019664322756792) (lf 1062939682415673380) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 2751782949) (lf 13087703092) (lf 118760409858116) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 810742494416699432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 138551351017536) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 1130531063107223622) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335435) (lf 3440961) (lf 16846028880) (lf 1335435)) (node (lf 1400875) (lf 900825483422752832) (lf 127557308317776) (lf 1400875)) (node (lf 48933166964745) (lf 819754091852234792) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 8855401035659521736776) (lf 16443547813) (lf 16443547813))) (node (node (lf 3020136461) (lf 3342703) (lf 90169080578056) (lf 3020136461)) (node (lf 11216124835161132335144) (lf 1135024764781297750) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 8707800064226900869260) (lf 98967589650476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823917) (lf 1130522262853320712) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3691241495) (lf 878301993499017246) (lf 8560036925811680657422) (lf 3691241495)) (node (lf 3825655861) (lf 8264961085922410414108) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 105564793733166) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056519836713138) (lf 828747553519894548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12886196380) (lf 963877534184423468) (lf 107763145932836) (lf 12886196380)) (node (lf 8523341879) (lf 7896017198347805163550) (lf 8523341879) (lf 8523341879)) (node (lf 15101321375) (lf 9371954894725486215220) (lf 15101321375) (lf 15101321375)) (node (lf 1139548161054703804) (lf 1130534359494672422) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10000343173) (lf 3162443) (lf 1130538761970434152) (lf 10000343173)) (node (lf 95119232770189) (lf 1144021520621748288) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013063) (lf 1144014369366392872) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638257863) (lf 9298122895628379537484) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828892453707908) (lf 3375485) (lf 9076680864566774104072) (lf 918828892453707908)) (node (lf 93091568025198314593337380) (lf 1144052854756982908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040845455) (lf 8265006130714777223212) (lf 16040845455) (lf 16040845455)) (node (lf 69826572574767) (lf 1130484879725854732) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3825393685) (lf 1080971123556745246) (lf 7674674278363839266836) (lf 3825393685)) (node (lf 516147) (lf 9371864809538799108124) (lf 516147) (lf 516147)) (node (lf 14564384969) (lf 9298077843139431333934) (lf 14564384969) (lf 14564384969)) (node (lf 69826975162455) (lf 738675561106538518) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88255274378863047984037892) (lf 878307492130979886) (lf 8560262118987189125158) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 7896071241543333707806) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321425) (lf 8265060179407863906358) (lf 15101321425) (lf 15101321425)) (node (lf 3318163) (lf 1130534360702631992) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3539287) (lf 5460866824533992112136) (lf 4764852231)) (node (lf 7449468943) (lf 13691805772) (lf 7449468943) (lf 7449468943)) (node (lf 8560262142083443769540) (lf 13690830888) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282160193960214593576) (lf 139654889193596) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 122889) (lf 107212853018652) (lf 9076842994153359736840) (lf 122889)) (node (lf 9002857885867424759972) (lf 10469310492) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432137) (lf 131952938975276) (lf 14027432137) (lf 14027432137)) (node (lf 17114718439) (lf 1130533258238197772) (lf 17114718439) (lf 17114718439))) (node (node (lf 1286299) (lf 107215269134376) (lf 130851816718356) (lf 1286299)) (node (lf 1400987) (lf 900806791724859422) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 7084369478396991160372) (lf 2056415) (lf 2056415)) (node (lf 16577896665) (lf 1130537656955863062) (lf 16577896665) (lf 16577896665))) (node (node (lf 88859811084653856798556166) (lf 1135002774548742190) (lf 134152767569976) (lf 88859811084653856798556166)) (node (lf 11953940561512599404548) (lf 138549069316126) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990885) (lf 7527172407557188288576) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 1130537660042870852) (lf 3490077) (lf 3490077)))) (node (node (node (lf 335881) (lf 3228003) (lf 7231790284410349322248) (lf 335881)) (node (lf 4362461225) (lf 14362894422) (lf 4362461225) (lf 4362461225)) (node (lf 44535388872717) (lf 1144037459110920232) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930667) (lf 1130484879457419272) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14161436819) (lf 1080949679992627228) (lf 82472767504396) (lf 14161436819)) (node (lf 105015777091751) (lf 6715398554930970476572) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 98967723868206) (lf 1761367) (lf 1761367)) (node (lf 132507192074449) (lf 936833944174329870) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 34636696838159) (lf 783720896249823267) (lf 8560226081394077073430) (lf 34636696838159)) (node (lf 12953559213) (lf 8855211861385427648542) (lf 12953559213) (lf 12953559213)) (node (lf 16980386013) (lf 112162266251316) (lf 16980386013) (lf 16980386013)) (node (lf 1024123) (lf 11007123492) (lf 1024123) (lf 1024123))) (node (node (lf 3825541159) (lf 1144013272338382900) (lf 129755526299716) (lf 3825541159)) (node (lf 13490512007) (lf 918828887084204072) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 9298122889031309770816) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 1130534361642156102) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p38336 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbac0f053ad8ac614929d1c3cf00924e8a162c2cf058a0d929d5d37d26ee4c829d4c46f098d4c860d69320a74f19bc34653a585ae044a9aac63f07a211149aa5377a6ee20da9d1c49907d54e8628e856ca73f16842b6539d8c621b1a9cdc63107e94e660b88045016d4e5e3a285f6a72b01649be53938e2e0d9245bc819116d20be45e887d0bb107ce0da81f28f7f1efc4175391906a4c72228c61308a14e3e0d68057264318dc990538d860607ca9c5c3c700620f72228c3cf08a14e261168364a70f00c49b35385835a18dc17881e088a301342285383835a18e40f053818c824b2a228c45107d94dfe0b8804525e54df61e486350a020fda446c88d10014926005801b24914dee0059379802e04429b5c00b002e4daa9bbc86b0ffd4dd641988268a2b17b437245118a2a14442b65373a6da196a9b8c65b26df0fd49b6d303110d4dae0b88110a6d309740ef5367878e18241ee452d87a210f4984452b8a56156c29653658e2618742fb53638c3a4c2a9b0c3cf24914d7e022817126514d3e178934e911b20644468656a6bb18d428383f6862b1924036840a86270c4c1a88314a5ef06ac97b534f835a4d3a9adc04126b301b404653578be6179c9aac51908154d4e007800b02654d460058134a69f18b403081e0a69b117404742e78e9a1d3c09b42e385ce0d24171534b8b420fec292527d80f249f29a4c5a70daa1eba943c3b7250d4d1e1b7836906d6329a09dc03d010e005405c41378276005c09b52c58e9e4b129a2c1b3008e073235cc46f09851ad607a810e8bbb1ae42ee86b4a68718ac32d5341812a02d299fc0a322194cf61d7830ca67703d409a53398bb6177437253378c3249aa419c8bb10660fd20dfc1ab006608f40df533581ea0452999c09501ad4cc604a80b883eb192c0fa532f87524a2a996c3cf0afa0fba468c2f711a2203e45c880ea6570f3c31083eea653025405b532782ca057c05b5325906a229645e88a4a64706dc1138026a6430bb40f0531f803217da98ec63907eb0f241fa531b879201941fb47f38fe622a644d88a8a63306d432385f6a62f03f428884fc900b22cc40253158cb24c4e0ef93119046221a425d30310954c3e112826c9e6f3f0415a8f36a61b1b8c06b84c2a6170f3c229930980860fb2983c5f70f0e1c642b648c1835649dc0e147c591821f1443785b487b70f1c1ed530587920fca981c8bb10654c061768c34a5ff06ac0df47938efe1e4a97ec06901111e463bf8790a5f31e1c97c52fb878e17fc21283daa5f31c542b652f7856a180401b81c0a5eb17fc214865a8133089404c80d6a5e703d408840bf8b560ee43da40bb8176003405f47598f0a168c3ac87b2a5e305741ce811f030d4bbe33584ed0e194bb61bc868b0f2d4bae43a887710411e8e3c283ad0b3a1ecc32183830afe1e8c3388118a5d31674973c785075a1ed2972c50b25c71f1c3f352e18b061e8a96fc4750f12169c36d87b506a619ea08cc7830f421e8c38986170bed044e089800f023102460d980410c3e0b540e9408f8122002c04752dd80d2023a96dc04d07d14b6627c84b10a4d4b5e2db87ab25ab232c43652d382b221c43eac8b90fa94b461db87b6a59f184c1f352cd8c2a19b2965c1b5060207ca964c6f10c4e1972963c601037d4aae1e892aaa58b0ecc3d852c387020682953c1a70b02067a003c00700024a9a960c2ad06c94afe152830ea57b013408a52bb81ea04e23dbc7850f6d4ade1e792b6a5730f3c0d9804f004d4ade1f784df07d922ae30c849707cd225645d88948f7f1efc45544ad894e12b428f856ca56b3c3c786856ca5671fbc44452b18c42013c1f552af90d620ba956c18d0266007406b47ef917a1fba955c519087e102a954c0f706c91fde02582db02291f0e3e187f68137059404d52a78bfe196c93783dca54b02840518af6a5471914326826ea53b15f423784e109394a3e258929c8fc74a3c3f152a18d7609ca3e6c7e30f9a21b42db529f8c361aca94ec4af04e54a6e3c281f50c8e192c3db52998c9607ca94bc1b503e94a5607d8132a52703d4099529181aa09ca947c8cd10d94a3606a928b844a09ca944c85d0b6d4a1e3c285a70dc61ed2942c1b50c9a07d2941c37f0789224645988909cd74a0c73586a519dd4a0e35086ad19d94a063c187a2a4ff22f4414527d8c9a07ca93dc891116620aa42ac8cd10a949e63dd886e90bb4914437485990ee21723e3c7c710b149de417886b0fe949d62c184a2a4e70dfc92e5271901222e43ed47b18f0a1ec2937c829117a2222936c3990746346a935c6710d6149a6112826ea4cf1f244635265813a19f492e525586ee4952931c8cb117d498618b835904ed497e0db81b906c94976112824e8ff31fe445d8826a4b71e0c1c686ad0f49492e3bf924aa4b31f3440582f6900749341df47d9903a1eee46187d884471eec4018222900f230c403525787a60f542b652558af61a1c3cb5253854a4946112838506c9493e0ad857b02d94936922881ca49715ec3ca52498c3a0fb2923c7ed104722ec3fc47cb8f96208a43dc7bb10f61762922c8c31181490e40d9241919a1f8a91fc8d30fd321dc3f448cb919a232a91ec385049548ee46588cd10351f263e487dea473056c2ba836d02d916ee0ae8591072e061a2dcc5bb0a8a16e291bc67b06be15b291ac4750981) (ReplayFast.packedGroup 6 0x179435754678b52065204bc097045d51969378654a8c707fc43a54618b5a069aa2fc06d010d5176237849aa8b716b40d0545980d2021aa2bc57f0f39515630c86aea8a723349e054518f7648e2a27c61907dd51360b381a8a75f01849d7544ba346038c88e54498bfe1be432c88871046506a9f8c3f50dde4fc2a23c887288b4c0c98e47198e3213f2a21c5ff03c14f2e2fe865a9b6f00d49e54bab97562f2408f8db69757048c0908baaa88316a41d88194a87f096c0ef543d808650ee30983eaa8731b64262543780864d62a1ac2a702014dd6035808a909f11bc24e465f8c564dd232ec84f1055172e32f85cb0cb950ce4438654a86318649ff542f80da48daa16c5ab032950ae239809aa8533db47b7856ca4c30ebc93054278c1e1bec3365425a4de5062a11d4190bfe00e4a10c889283f49fc167541da482061aa0dc05d04b618b40ef54198bfe1962a08c64508154fce98e937727054f2e23f92faa77f1dec3898778a657017c9955313a6264c729d0c5fd0cbd4dce30c83eaa6cb156c2b184c2a6bb184c1f6532ba63a18e412d9312a62b4914412531390724bb640081dea58f191c0f848cd8aa22332956c59b0d714a6e44c86c6a4ab193420552378c7e102a466c555098503f692b80fc91870114a0848bd8c5a4c5245dc5fb274122e63169312916b18b49f948b3809e4caa450c06f2559226e0da929a910b1e2491b4883879e4dca440c6ed279521fe1e7936490ef0f249ae487580ca4efa435c1ab258d21a63bf92ec8f471e8c974416d82b605b20c1c15d030506260ae81888f331dfc3cc41c38356070a0e0c1ab038105be0ad816e82d3056c0b4416b82b605aa1ecc3c707b10f7e1e383de831705740c5418782ba061a0c2c15d0309078e0d681e283b706b40ed43f787920fda0efc1ad03bd07760d681dc8f5b1e043d647a98f021ea23d3c7810f4d20963bf92548f2b1dfc3ca43f987920fe23cbc77f0f2d1eae3c087aa87bb10a41ee47eb904a1faa3f0c8250fc1211e43b8874903321dc42347c190321f023dec86b0f7920de4358836908b2284422483d914220f23e8c8a10fa1202645c8808907f230c41f47b991861ee2421c8c31085210646688409017233440548179136205a432c89b116911b6459846c909f22cc42744f5917a13d240ac8bb1029002645d80088bb322142ec486391061762430c8810bb1214e43f85d88a9f21a42a7485190ca153a420c8610a9d20fe431854e89eb214427a481790a613d2236c84108d9205641f846c868b205c1a24813902a0d123dcc813068900263dc80088f7b1ef400447c18f820022a0bc5ed0d614e6e02f939aa6af01dc9ab541580d24eca9c1c06527054e5620f9394837f181c0df531787aa4c5a9a4c78526914c76032931ca5c31e0c97052f784264bda96dc3cf25b522ae1e788aaa59f0f3c96752ab80ee4aaa9fac641259904060b181008e3f1e1c38f422f836e08ba3d7c7850f5d1ece3c287b28f6b1e143da41f1836a07c20f7c1b503dd05ee0af817a83ab06cc0ea41d38366074a0e7c1b3039d07460d981d083db06d40f643e9879e0fa21f7c3cf07dd19ee3c4867a8f431e0c3d0479f8f061e7a3cec7830f39102e1e8840a856306e415844fd87aa13f20e6c1b3039906560b081948f4b1e0c3d2524b86f6492a1f5c3cf07d50f9e1e783e6a53301d494c53d18b4e4f4244bc649112d4e0603a93808eb30ecc3ac40bf8f0a02fa942c07925094ac61e792b0a4b7160c92d537389220faa988c35906a60c3a1f9c62b07924dcc1f95309879e4c22129c42927e9078631681ad26220782126c24d0696094aa04c555098d219e2a783452812219aa09c6d90e150f7601c83dca82305c4087940f803a02d298ac20326290c5622383d10a2e0c52a06c6710d5d502e0be81a6a74718649d15253875e494a3efc7df068a502643b8816a80f01ac9c64801903220029d0c21927414ebe10393aea80b0ed40d3540389fe04e2a00c2fd06c94c4e10181ad2592097498953ff88de12829fec06701114c560d6825d0de24c529fdc04308a64bf29fcc67124694fde09c800f010d4b462d192d0a7eb00e497a926f07b94fce103932126234c4432d5299836a0c2c94c53f1a6da19629f7c5630a5d4fb60da83030c9607ba9f5c5a927d311bc260538d836a4e321eec3c70bfe0f729eec3c927b903f697c856d01fa13f29f3c0f90ad90b3e1e383dc82e705cc1678112a7cb06b40f053af835a18b49d741f580ea06d418581f4a7c718ac1fa53e182e2043a9edc1b527b54f7e0668026a7bb140c1fb5369835a4da293ec1b5060649f29edc30124f94f662ff86270de219629ebc62b26dd4e36325938ca7ab090c1b253d3a4de4d0a9e8c6e325a14e8637a86588a4314849d0535580ee4d5225dc4bb0ad9225e1e880770a46102a43ec6c70bb2225c45e887ca5af163c96b53cf8776067a264c46f0ad91316262855d09914f36304872a8f9f22ec3e74899916622629e5c23b0c0a120c9d353c98d8e227e4008819113d4f1e0c68134a78b010c0444811919a20441a253c3870a0b929e0c59b0b914efe1759382a77b06d493e53bb807e022245bc743116e20029dcc75506254eae03293aaa76f1d5429543ed879e0fb29dac03f010d4e462b1855d0a4920a641488bd00ca4e429d9c03d010d4ec601e8088a75f)) (q (ReplayFast.packedGroup 6 0x5714aea8027134a1bfc25095d0abab15ac2b083d1134e1bfc26155cf82c60594ae74833ab7a0d341af824f2b6e15ac2ac84b5094220ccae895d39d8a07dc1018ec329463b62ae8c16302ca08ecae595c909024ae47c681f7234520ce25e84b502c60594ae8823b2b96572424083cf25723e347f68027234618e403285e3037e0fac3f6840d1065574625a816302ca058476886f72ba63b0c11c95cb2b920f3c01395d11349574e25a816302ca05840d992b9004e572453695d18db2035aae7c1d10366178401355cd872e0efaae5c16302ca26444c98026ab935724240847d1d95572676884831f95571eae381f7041a3a22ae3cf6504023a12ae2d5c5041e080c7b255c59ee607dc7ca55bd869a0d7c127816302ca56f40138edd03663ddc11b815f11c257140508990ab8b3b742b58559094212d4ae1c0db1e1156f61a6835f049e56dc7cc8edd0ad615641e783d109463f5c7fc80350c720194ade8f77046e18340fb899325fe11fc3f69011104650fc25a8f08ab7b17840e855b78ad6058c2ac8165036a009c1e785e1094656dc76e95bd03a23ddaae0c0e51d4956f60af95bb846e56eaadbc5590ad60f3c25195bd2b6d5286a50886aab7b15642b583cf094608e44c995bd1dd156fe0a78ed4ab7b0f3c2418fe6ab6f17840af95b7047656ee4c995b98142238aadbc1d11d8556d60b181651306260401355b384723b0aad8c16502c64ae47658041009639d475e842d284556be2588ece839f0b540e755ad814a05ba348c6910d3a17daad5c57310061e5aad4c38f0b0e55cc940872f2b3950e627383fb01aa50e240fc39305e60efc407881e8cef1e2433b856cab4f15d4a8955a5825204b401355a38b1e1e040ad8575107d56861158272ab3f0f3c1e9849aab3b1a6c34785f69c0316342c78e00ab371a8425155998aea55faacbc5752afe49e42da55958aea55fcac9d2790b6d56463f185b8ab1f1874a6883ed2b1b02bc0bd558b8ac6157429455898312561e3f185b4ab0b232c92083a52aaa062435d80c10995560e2d093ef0995560627193a8aaff0ddc04f816eaafb11bc251557ba3d6433420a9204aaf3109c21290e0aaef47c4860843323f955d620384c4aae70e3c3d055458b0e5512ab8c5ed0e7155be2d08407099509d63a685a30f6509c613a835304e155b63a69348aad71d349e848698ae2546443455698d42126aab2c6d72ac9559e2ce9565876e1ed2ab1c57f2501558632581eeaabf13e4080555d87064a02aadc07103d955669de84c4aaaf225c92a830eaaab0e942cb87aaaaa711dc04d55518c360742a8fc1032a3d14562f38514aa9f15dc3cb554d81824a82aa5c61b039d55263a787b2aa8f1e043bf8e2e901b1ee440682f2aa8b0e3c94055438aee21a2aa0c7350f4154fe35d87aa90c7079499e47bd8f7a218aa9ec69f0d2617daa9dc3990f51216642c850aaa370e34a8d55398d7e1eaaa9bc2a505c154d630c83ecaa671cec08d8312aa630e34a97c57f0f41206640c8484aa5b203c3f3551b8afe546aa95c64703dd54a646587aaaa4f0924a92c61b03a5548e33e8796aa4310142fb551f8e420b8217ac1d905e9547608182e2aa371a8c9405519918e211c2d85517874a1ea491f8188aa2b19f41275513820e05b2a88c2e506b2092aa87c353049554363a087a8aa170a8c4085507aa0e121aa84c64103dd1f4e3e98150aa0f21143ee485990b2234a40cc819118d541630f81ceaa072314a80c84509111f4e3dd87d2a9ff01349b954fd80960732a7dc11b0e760c42a7cc615039d00ce3068032a9ef185402081d0a85f1124a1754f58076531493b9366a9e718e40ef46798cf20d92a3ec07128f953c637f866ca9df18842258882a58f01c496354ed85660702a75c04703a1532e02594caa9d31c5c15852cb80ea4b2aa73c04b0c3e0b6c0e954e580920fa2a71c43b07d9538630e83eea9bf180401946798cf208baa6ec6010c4e1bc4a508032a9b703d41698114a9b3188402783ec8a27144c287856c887310e444153f18c4e4fc2a6bc5c70a85535641987eca9a7184c2268882a9a301349b048838092220aa67c489108a214225dc4b909754da63199368a99b05c49a054cb8c2a532616981d2a98b0adca6254c78c1a0f6aa62c60b0381530e20a83f4a98311c433d54bf854a0c42a5ec40d292952ee024935ca97319340f854b780d64ecaa5ac4cd08fe127c5ff54b387b649bc32c4033806608dc97f53e580c20bac9f254b18826018c9b854af8c3e074aa56c03b082607049599342a957154429454a980820232a53c5db03a152961c2925ca94718540e854a18fde222432c549f90621f0c0e0549d80ca18e49b45447a88e1962a4dc04128b1526610784292929498e93187aaa92f140c20b83f6a92b183497f9277059d524e31081d2a9230d4c127548f88b2023aa46c62103a1522e224808ea91301040e654878b421492a42c041010d520e18c831305d630eaa24c62d28911296316820903bd127e24f85550949520631c806504ba4c4aa3fc6a50e0d51f61348647252d4b1e13492c6a84b50946db547b87620c42a3cc75b09f61c6c08053dd80c64f72a3bc72f0bed025e1218675012d51d61d383c4a8e716d441f886ea8e312641f7422d845a17daa37c55b0ac6131aa36c101004d51ae12f86c6a6e318ac2ff9370a8d3) (q (ReplayFast.packedGroup 6 0x1bc437c8ea91d32191c9658e8127ba12bc74a4117822e189c314862d1d523ac4744830328fa3b1208bc0350bfe058c0af865b04a6222473e927f0fde4d9c0198ead1d0a0b5c0258116ab8717fc0b1815f0432570c32d8253111249fc3f7814f1cea39f401a803326ce3a14756804b2b8b0b6c08b55c38432189c31595c51112570c0a785cb2b833a5437c95c0ab8b18b4315821902c6059493f87ef07ba053c73a8e951d1239f401981b51d0a012c1e88026ab87053c75455c1895e3a62adec671263156e61e783d108c956de30c939cab6b18a432d55b3891e0f9aad7c16302c2146409a54b582c6057c08854998c32112c9cec48f07d540a63b487a09f4f11541f6488589ca068214fc5e50d6d0a0e1418029069a0d7c127856b0ab20a7c76e888509463f5c7d38ea5008256cc7bb9029273a03a4808845b08b240d4a4c9024a73b3fe40af939d198b2bbc0508cc4a73b10442099025269a40d2957c893204940a614f82831f4e3a940208f77069a0d7c12788851fae3b7481495b3296a404425895c2a053083ca4590349fc3224c8084fa7853e039476e48859dba010cae046078296409214fc283069a0d7c127829f0c0e1564021856b09463ba411d8885008608ec7d395c9199d3e9e25a8f3581b63be2303c29f0c0e3ba479a8f9d81d23a627aecee91e6b12d4762c0db1cf1224e0af81610fe922162418cce8feb171c0d0460781ca0a7c30380df1d71181e07584b51da10fd61fa8fed08623fca1fac41b083e402214fc2830022004c1a6835f049e15ac2b083550ab2159c442829f04de0fd4303820d0436085c449835b0ace3b0c76c8ec90c2a19049c687f491270394303488f91264abc1ed47f58bee073c38f460787ea0d7c1aa829f04de15642b0856b0ace2214141801100260d6c3fa860707ae3b14107820b1d423a343208613271a17dc3b5871e8c0f1fd473a835f05060d5414f826f07ea181c376866f04aa3a44440888f112a4e74ad747f585060104ad985590ad6010c251834d06be093c1aa829f04de0fd4303815f0ac2159c3fa8ec51d96083c1058fd31f4e501c9c0934d1fc23d247e785290a0a2bd40508cd08feb0d7c1aa829f05060104ad985590ad600fc376866f07ea0954014834d049e15842b387f51d862204447889501d21b1c8d18631251e50a23fac6ed069a0d6c107820b0fea120c76c8ebd1d921dac77282e50576327a3fac6050cde1a3444992af07bd181e7548f9d007e083c1058f3520723ef49c08f5d269a050481443f5853e0a0c01483f50fea3b1411c860725fe1fb43f88895112256d475480431fb556d67628607047209541af83550cde1bb4363868d0c6256bc02195c9251e3f1aad7c35f06aa39d474a80e9251e3a623fac34d06be093c12a835504e61fd47ce866f0dda56bc73a80e911023a64447928f112a4e7474a55af8ab215ac1eb84a302be058402095b31d8603a424191a319aa13a40d04f9d9d5201047bd47f58c0a00a411c92ff0fda1fc43fa889511224abc7ce8ee109060f7a7cec60507ae19bc37686c711021a3431895af2b913b16762804f00863a12762ce9100823da21fac29f050600a41fa95b31d8a181c97f87ed112a0d7c1aa825501d603947688ee1251e19bc37686c70c623b3a1fac35f06aa0a7c139825502c6059495c80eb01ca3b447708f9d251e19bc3768ecf0c62016436383f5113b20dc44e55b19e923e9cac4c30126a53e7676584151f394f3e25890149f3b3b2c767842709623b42762c0e51d8520162c89588853f201414f816502c2036c76280d71cf13b160728805853e0d341af824f050656c47ce95b31d8639d4106834d06be093c0b281612b7a2fd214fc34d06be093c14195b11f3a56ccadb8ec3053e083c0fb8ed92b6a3b1214fc6070dda00a40af816125fe1fc440288331d72097c9e7829eab6f15642b582830086128c1a6835f049e56c47ce95b302ca0584adb95b9037e1fc4448888101b6035c77c55b9808605940b08f690906323412f80d71de556de02195b91ed2120cadb55b98086083c0fb95b709063f4cada8f86ab6f0a046464f9dab6615ac2ac8ee11ef656dc754804309463f6c2418bff041e07dc7ce55b781ca3b82ad8c283069a0d7c127856b02c615640b292b90082128cad88fdb1dc23aa4241823b17fe080410d8f9d9f3a40e4adac64103e156c62ac856b02ca058c95c84a3050601041a6835f049e19bc37695b71cea56d476281f10c4a190476c821b2b6156d610095b4ab6f08ecadb8483191a0a045ff55b781ca3a42adac25d0c66015c9e4d3c903bd0a0e1a6835f049e573c141834d06be093c0b1835502ca5714ad995cb2b6a09bc0da80271dd2057cadc55b5ab6656d4419856b02c615840b295b7036a009cae8c3d1099556f612f80d71d7156ceade95b31db95716141834d06be093c2b5816306aa15640b284a3079e009c0da826f106656dcada95bd2b8a3b72adec23704763ddaadbd5b704be096c7ce55b78ad615842ac85671dea097495a483382ca058406b4283869a0d7c12795cf06aa0d341af824f2b6e20cc13695bd0ad6058c2ac81652b8a08ec14195b5004e0f3c25195cb09063e1c12d8ef8ab8b3b1475c8ec304b608e4ada4283ab7a08ec1a6835f049e56f441983552b6e09b44a695b70ad6058c2ac81652ba608ecada82832b9e) (ReplayFast.packedGroup 6 0x4c745af88391002077c12a80c526663c227e7cf9904023b8480894d31fae0d7c0b1834d06aa0d6c0b283d1096212bc784904504ee099460889510856009c8128047008a1da47bb8f3120920b9415d8c0a9f5b3b84808835f06aa19040f8928f0c8207cc0da8ee120220a0ca698fd71ff210547d6820d042e3ddc7dc80470c2a0cbc0e94fad86be058c1a6815f02ca258c013804704962ff405d829509c63162414c829298d3e760b18165036a01e40134ee9a0524bfa770cee91dc23b74266835f069a3c6e125856b02be15640b280bb016a012424d4ee99dc23b74266856b02c615640b280471dd23c6c266856b0ac2130c03380eb1d493c6e03680731d4a03847844ef188a204f47984ee9a572126c9934ee19dc2039c7524ee181ba3c2404e806705053b662cb81889d9f19242054ec38bf6082432c4ec18af60dec3cb4eb9a4860efa758c42d086a3f3a754c07929713a560af8161033d3a4603684c29d130ccc1e24e818032006c31d8fac9cf33a447504e7582be05840d04bff8c1e19b23fac74d0a490fe65ff83f901b6037c73a43f997fe045c1fc8e751d723e740378ec102be05840a287f51da90fe65ff811700a60d340af835502c203a40728e991cf201cc038806f1d2a3a247408639033e06842e383c51d3a140c1fc883910023aa41408ec303c60bc475843f99d1218e41fc4ea9a6d212d47544ec397fe3a2410187651d412ffe08b806900da019c7618ed911262ffc76780db1df93b6676c8eb901d23bfa76cc0db01c63b42761cec101b63bc25ffc11700ce3b0c0af8161033e0d541a68503078a045c0338ec300d6002ca5a8bff1d97050478d4bff822e002c0af8161033e1584a5a80671d8601a42b3806d0a4e0d541af806b04da2ffc0a08eec9d873b5406d8f0097ff058c0af816101b6096c5c78141023e3af4688832d021d00ce01d860d1d8600ca35ac6190086113c9ce4117822e1ad40af81610342139404746b597fe3b4477486b5258e57025ffc0e917fd3b0e93b83da97ff3ba435a92c72b651ad6a45856b0ab2045c77481b52ba612741af8163069a057c0b28ee11d863b4480686b507a2009c02082492346083c56a80a117fd3b0e08b8ee9036a15ac0b1856102ca3b0c02095d49d87045c774948b036a574caeb803f01d23b6476584251d85575e2b581630ac20594aeac0272b9f0f442604ee18462570c77095d6ab870104ae74ee1836a574cae18ee1084a3b6411b8f729dc306d4ae995c302c60594a8b95d507a2009c01f80e91d873b0c76c8ee11d7a083c37c86272845522e2b581170ac2522c26055d79da208dc8d155c3ab863b2aaeac56b0ac215642b38ecf046e50a2ae9c16302ca0f3c0218026ab67038c75c4ee9ab6603a477455cb8db209baae1c2371ed156cead98fed1da256fcae0c0db1dfd56fe1af835502ca058406b84bd04dd56ce7c68ed1022e0a0c0b2816100ca18e406d8eff01ae0954a4291a303ee077c3fd87ff0fde20dc019931d1f9610340219534aa2f0fc435a54ff8d7613029d2c13d1ea93d760af816103453b26adf8ec89e9f165ca8b4e85827a3d3a08bc1171eba3a127d6c60f06b6159c33885f70ed61d9438f4f5d822e3e72442c4b11e09045e08b8fad110a3d742b58561274a18fc26553a5910a3d7414187010c1e4e94220866ca7eb183c1a685590cda17943b487a10d5d3b9601580311d9522160b2834d06be3b9412482830e023d740af835502c2035c137888527e93b96772815f02c2537e27081a0a74b15ac2b084ca9dcb0a0c380834d0ab217743d082830e0217740b281630c1e1acc2f785f1004e537c0af87351dca4e9408980509dcb3ad47ae835f06aa05940b0826f01ae3b92a6fc60f091e11341f353a5869a0d6c32094f92b9e07cc39a804b065e0b82814d24703bd3fce7f9841f082a3f3a7f9cfc708563fca800c34d0ab240a27dec02f00563b0a7d6ced901ca3a827aecf5d096a3b927d5c35f06aa1b9425a826c9d5b12bc748842d08423ab2748ce9508263a4279acf35085a10cc7e54f359d3210947484117822e3e747424117822e10341418fad086a10b42108f351daa3b2c767848f29fe3eaa79acfbd09623b1479a4fbd9d8a3f1a7d6c117081a0a0c73a80db1cf212c474a84131d223b1630c95b2822f3b1408b8f9c9e933c8cad7813d1e9117b62f686b69f573af409e95af1d813e7607580e51da1045e76281171126039476a4ee581be039475c4ec5822e3a744498e859f3a39d235ac56b0ac213022e5c20f29bd045e0b18165022e1ad473a8e9125723a1410794df29ba1fbc754888902ca058c95c8e85041e18042e593432b811ad635a80e51d953ab62578fc68d6b086c0b1815f02ca4ae40728ec30c0200bc75688890fde0704159814502963b0475e804d0d693ab60b2816325723b0c30085cb25924d0c37c8ee11d9e12bc768430380b20fda08bc1170436570c2ff8ead24fe22242e593d925ea56d49a186f90c5a3b147728ecf1ffa40047c580d9060651f477e4ee59dca3b4480a80d9097a3bfa772c4af09623b8406c8f0c9d8b3ef47d584af1f593ab601883dd26ce3ab40728ec89d5b03940af8ebd274a3b92746c16302be012c0884117ab8617fc73a8e8d006a045c10782031d0a3a2476283dd26ce39f4a738eac9d8b4e347588629104e49fc98188890caa)))) (q (q (ReplayFast.packedGroup 6 0x37c442900c90d706047fa886b1ee6011c770486b80b221ac7e98031050606040af860d01d6037c8068f05092a12d405d9039046218c4a6a92fe9dc303ac740900c90d7060421cc619009251c2014c0eb00523c241fc80291dc20f4414184391f3a012402280471fb61bc4435443987f200a40758ee11dda06040b181651e624ae421c91a3202a3e343008f1e9e6356fc06f8ef88873186421c4eed83023b7400593269dc303ac01483f903023b8400580731d023bfa770c0eb00523c2477685ff01d63b840144f239d020602770d5bf01be3bd47708f1f80ae22f2776c0eb00520f441fc8f9d008a037c78f8f2709623bb278fcf090506037c77086270de2508a784c4bd095e3bfe06f8efe9de3037c7764ee18ad615842ac8567279e4ad2435c1611ed23c8c3008fdb0c4e196444487ef25ee04f4ad8402987f23b844358029006200bc075818102be059476e80bd048e513c7b4486b850606040af816510d603ac05b8e81016a3c24118824710623bc48d14f0988f63a9476e486b8302002c4358f0908f63c7c93f8ea501d63b72435c04700160a0c1188f1f0fde21ac06f80eb1de612d48d14f1f9e3e20d406f80eb27c63bf425a8fec9e3f05940b0805900ae01547c58efd04d2035a784c15f01753bc63e1886a9dc30fe4141818102be03ac77080590c563bc480a84951d0202ec014804704623deca6a886a9de318ac141818102be1bc47788edd264e02ec0148049008e08c47b4860129413bc6315805905064dbc9ec4ee1850606040af8ffd1fda12547409029017600a40238fc704623db49ec92b310d53b7624a84991f953b2e08c856106aa1eca752c5ff07b53a46944879685070a0c0c04e8d865e04da141c28307f2113e023844e85070a0c75a820d1efd2f2602694b48f7f1efc9e648939fea10547e9444f8c36091c0e84283850601a4a0a811685072f24746934d10ce113c2b085671d223b2c224852705063b74752806b022e082c4498f3e9dbb01ac2b585610ab2159c08b820b112650a2752c06b1d4a045c10588931ee13a960b2816300d606d4013850302be059408b829b264e02d43528a9c85073a940ff82829d97113c4338e9126ea07fc307820b1eca074412383f89d4b07fc7a04e919e8a3c7c0a08fb09d1b3a442278fb51d1a07fc7ca4e91889e3a3410c82031f053a360358e8c9d031254993444f8ad615842278e8d00ce01ac03680691e82080c7aa8e8109953a369d981169127091cae1444f889e219e01e800b022d113e22780870c0f15ac2b080671d21113e047808708b2116c03594b50506080c796814120410a0e7658f90830305847709011112610342278fd705063ddc01d860d03023a9422c845b0886409481a8ff90c56181c0fe82131f323ee44338f5927ba507c41a4bc9807e52d2433d58928b1181e4498ee12022060475284431ff2116c81a844f1fae0a0c7bb860d081a4f4c449844f1fae0a0c7bb860d00761034167418182be05840c0902503423b842e3901083033bc43038f0900de0602303c0d91dba4dfc30341818506224c770901106be0d340af824b022e137c05d417f82fe060443342839792002c02382829793224c7709011179240d422d84571d4a409474694cb20893a364498bc9206a3b848088457204a116c3038ea497933a34770901111262f247528459204a3eb42278fd708863fe431585ff036610340b1834d06b605940b08f3100720b3c413930327ba3d6403480270bc2074c170832f02653eb64498ee120222f247528459204a02447dc8fad029a3cc27d6c16302be57125e4c1b311263b84808816302ca2f247fc83d1087e009c81280771de305147ac4bc9912601f4328844f07e23f3c232460782963cc2227c44f1e620134957844f9dc24044449844f1d4a112c30348939f5a3f847eb889317923c24039806700de3bc2957d4b51e612f265e4948a9de33fe47528f590842107c81a8ef12049224e44992af1f592f267f08fd71dc2404481480d91db9224e9ce81611f5a014c77090110ac2159c033806b00da01a44498f091f323fe47ac90250a4e18e428193dd179220e406292eca73b4e74a45c08f1d494e76a45939d2069522e7f08fd71f5a002c10a8f770c420fb29cecfe11fae3eb40058ee12022534c1af834d049e0834a518f769fc33eb47f0806b1d4a01c49ce4fe19f5a3f84957cee120223a9495781451eb201bc9cec0df1e113f867cc8fe11f5a3b84808835f0ac20d542b3806700da01a44498f0904da3fe47ac90250a4e096c2818d2ca08b053c7dc4fe19fc23a942168415085640d47fc90251f5a01dc7ac81430ede3ee27f0cfad00da3fe420890251f9f3b847f04fad85063eb481a8ee1202240a47eb85ff1f9e3fe42579045273a00a401e80471d4a3ddc216821529160f6c23d9048a9173b8480890291fae49fc44493d8a73b3eb481a8ee120223f3c7fc84af208a189c1e890291fae17fc0b1815f02ca02d47ce8027096208c47cc81b31e123ddc02e8265007607f47745029809212449934fcf9f5a40d47709011209212447eb84131dc2404482484911fae11ec7d690351f9e17fc315803120520f6a824c35f069a057c0b280b70176011c125502980b2209c98194c29f5b0a0c7d68fcfa7623a927d6cee120220a0ca698fd702c23eb47cc805704023f3c7fc84150c72) (q (ReplayFast.packedGroup 6 0xd929d1c1250b2a061a9cec6852a9d4e5e2bd957ea70f20942bd92672afd4dde2fb875303ce0c3a9b8c35904a11d4e3a487530bed1b2e36586d10bed4dbe152947aa69b139c385531f8b42131a989c385038e4bfe112824aa5db0fec29546cd8d9a1b4c2fb52e5881e4f5a96bc78125ad0bee20982fa9de310d47784e818c723a02303c4190c0d3b0e3168ec29e6b0dbcad54ead9d5a3cd295dc60d29594ae62129424a56b1094a244ec988523b22957c41326e13e5630e8f94a5130e8ca9c4f8b88de3e2a92ac5fd2b6920ce3058832a23f0164a6150758b06566a836c3732a25411610794dca073018ca4b503580de4f1a814c03b2929409601c82cea02b0174a1f4817879a205a27ac3cd09e9088e0d7822288db0f2c2364815879620527e3c3771f8d3ee62cb8fb89f630e7c7d84f9d8b363e727bfc59b1efd3d961c48f649eab0dec7aa474b8b4e1d2a7a2c57d1e893b960368ee4a02300eca634ffd80ca53ca0e7c61f039d3fe621593869feb00e49b34ff3809a538a7f6c203283521de03188769f231bb4318825f0cde1b1a779c5a91f21075630d81d485970b2c7794edd8c3a3b727f0c04f29193f6e1c195629faf161cab9445588aa50f27e9c07924a93f3e3c1815f071e1e9435386950ada13dc2fb4fcb8ae213442db4fc78af256b27dec579077e1f64ad64fb9874a1ea27dac37b0af61eec922816d2a3e492a7d8c5932a193eb63a487530d213eae2ce83b30f653e7623784e1098d3e662be84ef0b913e561f385852b1d3bfe2bc8efe9f230ed406a81949f1b163c2da4f8ba86212727c3c58d0aea16d276bc6d7017d3b5676b8ed50ad93e0e09794409eff15f427085c89ef74b940c34f778b2a04840c34f738a6a16e27b8c5b51edb4b543d44f698b560ee43d94f658e6a1e7a7acc6d5017d3d562bd816e8e971b7c3a587ae9e9313a43844f4588de13842504f41823e060a79fc16f1e631f8446487969e4713a42e44efd9dfa131a78fc04d2a693c3635692e09e131b6c2fb4f058f9a0622780c4e327fd3bfe050816e9dfb4ccc03984c08f630edc36b87b09df31d2c9cb4ef5877216ac05f87b30d9e4e5a428c29d1a35125e1dc942c83ab011c12381d4867f123424b856c85f717fc9a1803128410be617d833f05f11b1633786c4867b0cf419d88509de703dca7444a580ae1292778c5ff28ca4e1a772c44327613b7602683ee9d97184c2964ec9840e510a75ec06925753a069ee937727c921ae435821b0402447a435d06d040641d2433c16302ca21aa419c2bb0381181e03293f08ad749fc752444d8576309a220c0772b5d0fe626f86b885070bac0f0402d8bfe10a445e4029805a00a475a402d90ce0a0c0c0816302be0594303840d005a045c7409327016a3b7423d8499046211040da802707a215ac1fc444190ce05940af802d022e02d41188181264e126423d8edd0c0e1034141816108824cccadf82551d7a20cc7644441805a045c43381811dba181c2069327093205940af80b5046211ec740828307f311344198440805b181c2068867030201b4035806707f200b49938edd09323b2ca2546078c0e0fe2765c16502be02d4118932708f60a0c4198eca8c0f219c303808890671834419460790ce060474086069053183401d88288ad715ac2b08eff09813b8603384c29d973f1c7c3932b1df13b267e38eb11f0d3af62b585610ab2159ca148f651d630194782483380763b82414d3670576527a226cfcb01c63be2220d1a301c63bca1fac03b0c1a4bfa015c6a5016d00a60c088330056110401483f507f210349d18eca87eb3fcc22683f4805b3a041fc402b906600ac79183f8805700ac784883307a23e7401695bf1df900b60398efc805700a4414802b005a3ac47728fbd1d7a1144a658ec89d6306044198829005e00c47788eb11ed13bc60c088331dbb057c0b28247016920a6419818107f23a04a8b83f907e20604014860f0ac219c437d8ef10d5e1ac423d8495048e3bd435c8eff01d63e344148edc9dff05940b0826900e2035a77ec0eb1dfd3bd607591a29de320cc1fc818102be059405b86ad01693bb600d931e9dc30f6c93b92fe9d631264993444d889a56da419c181005211044198eb10c8215ac0af856102c2130438081a109ca2ffa758c181005220cc32085610ad6002c08b8eb104d211042618ef108ae509a419cee1030200a44198efd01d63e32419c00b1066037c77a4ee1801600a40c081d71dc23bb477e88331de3002c08b804501be3bc40a58f009dfb1c0400581170ce218ec7d586e31d613bb60058117009211047708ff3030200a4307807d05063bf423086fb0c7619b2770c0570882002c08b818100520a0c7708eed1dfa18ec75882551e0a3c260758fec9e0b18e49894efd83ae002c41980df1dfa52047864eed8016045c380849508ae4fd2770c00b022e01242068ecb9d961c0424a93f49d973b2c20a84271fd93b2e7e3841b1f9520ce1af835504de20ca758c0110026183c1a685590ce21bec3728ecb110b1abc05886b0888300a431f8181088203ac80e44418e0211045ff402980fa06041fc8029081a4e8c4428421085a3cd47588fc71e46002c0228f48910b00a41fc8181081a4e8c7e98427201a3a042159021082a3fd400580451e5a04f4ad78f5490d706cc0238026805300a41fc886b01d6) (ReplayFast.packedGroup 6 0x5a5e0378132ad2b019c0435693a7fe126cb48c049268159b6b3681a0ad1f1d3c188568d8cd61deab45d33300164d02926d24d24955a262d49580ad0f0e6c1d18dd8ab6756cc9cb5685875a5712af5c4e72bd55a0e30b86110e05426685090990426429ab40d68104f60a046025681982e0a34649567f8b56495ab3ec64b0ee559ee3ec83be9ef716547bd5679a666002c9945677aaa61b8401381e904ed525e033806b04d951f63c18f69017e16ac321947ca887510ca4b56758d46543ea8783c4ace7190c29753d58f060e142c38fd72a8a0b5c16393d502f55846a2c9611010d59c61f788b300920922b37c3a9078958561c281c52c294de69da803f26f159b61d583c4aca7191c372563d802a07b263dc6a30e0905ae050816a9893312463d83a9280958de053809aabc30dec77f54c3842e086c10091b0a69b19ac9a654b5a9861f9a63dcc4918f60eb4a5a524f86f6493a7a7c3fd098931ee7a78c7b292d3d3e62483c118920e9c7a7955b03da50c403a83a7075658dcb1e95e116ce047c88d563d85022e44b298c169e9f31241d38f4f2c6f344c1408c3cac4b1a94afbc4e30e1154e627b87470e6254e2a1ed53d2a2617da7a7cc4907560e9c7a7963718920eac1a881d917220c8c03f811f22de57dc8594f4fabc22d9c63f8f4f023e50f4450912105da4492a1ed63d22d13126b1281a718920894948962518f650f470155db874a165caed9554acd74384107909eacd301fc19190aeaccf01d4779562586665892b32c413218548fe1d2923eacb342a410190e09a470a941864c4998f65964691828118f6596462455f986f657e2b2cc3332cb1598e7b19661827a3cf279fc37b0af63cfab2fc141210d59760158248acb7232c7d8565998f65894a4bd4971a45595e24b9466acab15442aa84caaca701fc191811f2115594623784caac9f15a4265564d87f6592e2d084c0ac930d6412455fdabfa42a2b23cfc52086087475b564582220b72af6d5ed220d590e19181d92365590603380872c7f003406b563d8b2e0e948b7818705da1fa44698fb89e13169c3a58f090f6958ee2ca83a51f620494aed5621874258823e9c37b0fa6493a164c2c906c958e62358488ac6f0c8c8d955f7870a01a4afb8086ac6b46cc8548211233157de0e295f6ac670e140e2810d05b958c60ec8323214158be8ec91850286436ab16c2a50e9e0c3ab15c069027148fe112826d24d2030435d923f1db14fde03493f6ac53079c137562780d607cab12c3850789588e06a932eac431afca38923fa47e555263dc3bb18f558663a78f6898f7586463d561f8b264a22b0ed35328b1586e1129290a6271a7c9895619a8860894b0bc1a725230ed49485615815a0922b09c755025e0c42b08c06728cd57fea9595feac1f165c978560d8aee12043cb543390f650cab05d3ed2a564a140f6955b2c1301d4ac15607801607b2b02c0b30b0a4ffab01d3650a4d5806ab0928503da01d429555ffa50a556c26255fda13e07f487055ef854a574492987872bdd57ee1c98321077d57e6927924b298f040ca6342f982461d0417c55f7807e0b720fac5ab077207d2afac36f0f2957ce39a8fd6a5231b6494855f18d463d92af1c6bb2bc557be1529253075e1e249bb55ed81b242caaf5c66b08cd57a6352824c9deb02fc3648ef49c77135471d547da4ae04620fac1f528fa1edaae2c6d52b89579e35092e0abcb0db477f55e381825602af0cc17018a2d9aa0fd41f11a9577e1fd84c4abbb4ef429555dba47e061aa7dcfb929f6061aaebc5a90db2575aaecc5530ac6128aaebc0d52b0154360dc950c8f6308941db86d70f6252e43259268aa9b5554aa68ed8aa2f1b8ca8b55d586a20b72ae9c78904520d92ae8c385038e1cdc16f55cf8b425602a38c59728e1566e3a7959aa9ab02cca6a55c58b4e1ed224bc0d1092d570e10f824aab830e840c455bfa48a1e5a9efc0d327bd49460b182a724a156de2bd837b2b6605b2ab9c0cf2ae55636086958ca83703141d0941aab67499c92555b189da51faad7c70f0f7d56b603a81f0a4f749ec34655ab82160434013489b89fa15b224bc0cb004d07d60fa889b00e2125a976c53f25d951f6a3e889b00ea0652acdc5a70f65563e1ac834b06be08b2ac4c35906960b7aab9c0c9004d558e1e995d0aa9f119c24784649b9f373c0908bb2aa730aa438f47bf8f7e3fd2556c2df05c2012c0e849a19342268c2fb4aab95562ab42fb551f8aee15ec59c5517876e4a32968c74d25a1544e23a867aaa1b0a9c01354f3997e09ec6914f3186f215ec7989396a9bb0a3462454d58b0a05eaa63c72105c9530e3ea8156a97309bca50827288e711c4239822ea96b0ee40d3422da4be08b41b254ad850a0a4464954a180e207caa4fc29705223012a4bc2811891525627386d5291b19ac385548b85520d92a3dc3cf07a2117aa38c0c503114dc69b882e4a89f0d9492f82290bed51261e995cea85b0e14a164eb99d724bc2a21c297050a305aa20d247038150fe060811b28cd50f614d8c48a86301ac0f64ced853a0a44676542d84960b0e16183648f6f16ac1dc87b698f70a5c14e8c7aa8533d640d3542584525302a10c4df093d200e1c98802a83f1f2c1df541b8b2a06229fac7bb1dfd4fc626f93fea7a70e2c059824e9e8303147a053cf871602cc92e53c78762))) (q (ReplayFast.packedGroup 6 0x9c26e7c3a5023e5b24b074261a482202c408818304c20bca3dcc2a30f712f8e5f18dcea4d7183c935578988de137c24d577dae665df42fb563f80ce58fc04457878c3e1ce2183c30706c95e1606c910ead2f5dfcb4b4679803a0aac33c40bf8772057c3c2838f24be02faa96c3b92c3209d409c4307860e54b2bc1d0652216052c87b55edabda4492bc0c03d26515dfe00e801701ad5df6776802101ad5dee25e84b508bd5de60dc8023003204d418b57778b4e12bc97357758d525dce399879eaa5b03ec18ec71b0561049630b873882130494084418b85460c742cb83a30e82049417a952d03155dc63328464a9ab0e2ca6a576f9caa0a6c63556bd87525af40d0576d82f6539c124576b83fa4332b62c39f2d8951c61d19470aed3041c5a156f3875e5bcaba3d74727695d9e08990faaa0b5414aa5879eaecb0e7c2cb811f2d435a840c357638eaa04d2bb0c3832e811f061da87c0aebf012c124575d8776069abadc12f1de501ee096840700f55d661b78796ae9f1d1cba7575789ee15b2baac74709ee1492ba9c7210ee15d463a387512a795d3e3a88690ae9b146c3ad574b89f204041ae856ca60f192498347b984420dc43dc57498d4a4f4aba3c01702295d1622c93baae870dd43cc5571aae21ada624c5a118924c7a160c31f05815d061d39716ae7f14fc279480f815a05ea12bc7e50fce1ee4407825705e55cf697c87389e1b0e34786573b871a1cbc3d05739871a0d92b9bc2490ce25cd630d86aeae67007c00c80d685ef0c7c17b550b8736542a938d27120d91f7e836839b05461f7ab6dd6db20d95b861bd96e0ae630114087572fa4ca207238ec71d09f20ac2b96c31b2dc95af6b8b96bcade30ea41bf96f0ab430e94ad0572b855a0c3aa04c551281126861cc89a089f713ec38f48d1873e5b143a0812311a1207e151881eae4b5c9407480eb20d15ca6896972781be435ab92d10f01ca435a40fc31b103d5c8e3c382af06c95c8600e800f016d553692088cb2a995c7e18f82bcad8b164cb62571d8e1a12d4382571b86ea4e72b3dc3272cf641b2b8cc4b528cd5c5e19883c4ae2b176c372571382460422b88c11321ed5c3e350879cae1749044658ed92aaa0304b85570d8d4e3be283ac3cf07a659f483a46a78b061a9ab85c6bb04ed5c2693881688d4f1a9c399879ca8ef160c97087a10d2a1a9ca3b57078c7e17dab76c7212dd95c162c186a11e015a4e2c186a108de5a4a409c80910255c0e3ef8168ab370eccacd5701873e08cc40847c19016204410f8ef301aa046c13681d705e504261cf874111a23ec2082c10502121f02b7fc34b25215bf60f2826cadf70c1413656f984965bde02396f58c2a074ab79d241119653ec1ac954cade3089493288cf0fca5532b77c67d0e191f4e08387d2addb06ec15f56eb8e761de2b74c6110e7157de36c95f6adcf15ec83656e587260efa932c37b0af61eec9229264aa9b0e94aa656e3843e4a42b70d5e124ce4e729d1c39d274549967aa92650f2d5b7e1df872124995b7611283b52d795226a4490b2a927013ca4956db8fb6202415e56d9acda06a2b6bc00f002e021ab6ac24f04965b4e02394ae8e5b007c00880b68e53011c02282dc8b9b1cb42e68728ada318040e04c4989960fec27941e983d23122b67c67309955ae6170804b05bd5ac60b894eaad03005400580b8acfb008400980b4accf165c1d281869db30e9476c41e9ad020ea40f483891d11585e273866307fa118ab01d353011156861df92432c1d556636c9580aa3b137c2d283fb01aa1ae2a6ec5ab01aa3bcc23786e327a2131cb2884df112d507e11580a928555016390951c9c070fec65f44498892474a65fc5a12c0528c606a8a3083d307a4624cc49293e537465f4be38246047c5f14ced8d7603041384a318db209c2516d55904e107a619981e890c704ac43141e983d25ac46248ced197e0a5470149a38c2e1ac20f4c1e906b25ac4b0b968089271984b3e41e9a80a5ac4b5c9681034e07a436c84929343507c3d544939892124c1c382df03660b84085810d2d0255ccad082712cce009a0f4d6b92d625a041c3940502be4e2462487370e6207a436989a113464e242fb8291145907a6b5c96b1034e5a041c3940502be4e2462481e893470a4451841e983d2124e5188291134507a6b6587310e6e0e1c2fb86610e0a1c2c35b8495092656340bd810b2ae6568413881e9004d5016b5894052d015b361159552ad9706dc0da826ead9354b417956c785ba5a9c0e856c58e821eb29bbc2a50e6e1cc49bb53898f124e22b61c6dd0dc217dab60c5e50d615afe0958127004d5af606a8ef32d5e5aee03a826cad735ac40d456b785be012c97956b587525ace1be83c4ad630df4b379680a9171e1ca4556af84e609b432381f2a8fb0e24aa040bf8b0e057caa2947d0ce202faac6c585070e5632b56d3b5276605eab55c4f90ad9584e2d0965082ab1f9c3ea8154aa43131c26284752a41299e1d8961294cb29945338026a9d75a9ca7582dcad5322fc3cb54fb8b2e0e9492088cb29f555261d99548ad4f0b7430f82e0ad4b1cec2974191832203f2b51c3b1061d53ce03b8138a78f0a949e354ada95a53ca556c2df0c362ab2b50c7e70faa0542239c47306c95a066249680ad3f03e4088569d803a0442b4dc8d30fd23ddab4cc3bb0351) (q (ReplayFast.packedGroup 6 0x1d74c2788c11cb60a6c3f9585d8b2216dc96a8fb8918323043f986130cce19a43b2876330a661728e2d1c521816186c30909f03f242cac30d63521823f4c20890c8b0bb3864041985921b5156e2ad85c89c23135c2698e10b0a719a404757f786fa5fdc1e251c9807648cc0e181f9056e47228dcd1a1237207e48e94f6d8b1e3db2c28c03b056e614a8e2d19f04224742460d8510fe6184c30a86690bf21d948e2808f30ba1a1c342807f2182427c859803b07b20ca44605223a34647c4911803b30a723041ef5223a346488c15b91d6a38b1fcc30786150cd21d94c2951ada3b646b40fc91c4b0a7614c8d6821123b5617e7e98755277961463f986150cd21d943b1808f245b47648d3821121b51fce309860f0cce185433487650eba1d8cc2887f31efe48b2a87c37f2a1d61760479859b0b2616e0a7842b23a1616686090b30822615e0a390c9112e425a916c7630eba1d9433486150cce183c30998510fe617e491698312edd61561a983c4a45b11ec91691f6a9eb105493bc143241a225c8c2522da34e48b48ec803b298a48ce93b83de8fe71fcc62c8c510d0a47fc8ed91ad29ea48ca3f9cc5f0fe631b434291fe8fe71fcc21598530d0a31b2c29c08f21c51fce047808121b517363f985ccb0a31d74307984f18dd46868d08411233d613e1c1879eb09b047c1ce919ab09716040bd571385465c4ac24c58f06de0e642db886d10de21e446592450f9654ec3ca83bf0e761c8418c8776afff1cd4bff58478706579ac22d55525aa16e2c21c53d034161061d18f70aeeb15cc637562d865e58b20b5c57902d54a361da928ca56b080c95a551f871a5dd2419c5732a3d00de01b8832ab4f0dccad356cd819a5b3227dc2af09f560fe1af80290cfa0d341274fcf8b0e3f3a0bfc15d02fd56162cb9584a907046ca414e918ae63a42aabc0772aad60f61c395ab2a1a0b92c1dc5391bc15c8e0b19722b0731d542925799b072279cbcc894ab0735ff41d2983787462462bfec58f2ffa16d2c1ac51930215e9ebd3886cb0670e641ca83931a3160c629c8c52b05f42e421290d8b05b0de43ca582b8ae615d448258298b1e16445b65827b04e291aadfc36f2b7d609e2998a7e97d3163c2c8858d17d160962af84c2b0470314bcc5821a4ce550ac0fc3971eed607603a933ab0371eec7aa809d070a093c1ac8fb4ab830314ae0581999ee578457d581781be036c0719064b02b16842935813a7320b7282ec0eb01d24172bc7c55b2f1d604603b840ab01f005400580b4b01b46c42db580b8c9a17dac04c5910fae1eec920886f0312038c2db4ccd8a723332876c3a525ad419e833907301ca43b28ddd2990a49085610a81fb23755e8e2b88c5ea2575e8c89580eb20e5601e85584132159601639b9804a6e34dc41f45805838e188aa1ec5f7045250f2895d7a322555f5ebea90b92fae4362c01c2f1181960062ed840aa0cf036c06f9066afff0e243d257a5af4a234a7b6cf6d0b6d5ff6a94886caff7163ca9d57f9850a0a4464c57f786a20d1c16f57f5aa5607c41d8812b28cd5fce9428f831fa54eb69d684caafe3007c05a57ef803a003c05c57ed83ee083485157d983665f62bf5c5870f495fa61cc92d6afcf0f44bf2c55f0ad21302bf1c08102ad5f8621691e8a78f05849e34fbd86ee3ef2befc95f050a254abeec04907d95f6e1b6816eafab5f548f98415241545f6865917d027a4542becc1b704955f5e20990c4afab108421691e2afa715c46f257d1aa862e52be7c57315215e461c395ab2a1a5e42886c67d005108de11c823722195e5626b9794a5634ac41f392db0c3a0b8a885d0cb01ca442a853c219214d5f36308861505bd5f2e0749066af9315cc6fb57c78a6a37c2728c5351ca15f162ba857116694dc60279370af87418c07490aeaf8315c452f57bf929a0a444ae579d8aa25e727b8c58f1ee1530ea6190a70406086485050a7a986429c0ff90b0af7b160c24d489b854e226a2f6c5df0bd9226e1ae82a911355eee1c3950d05c20b7c0d995aaaf73161424d579b86ee0decbcd4ac581422b12bdbc53916e90fae1f580110bed0a7e2ed829eab0f1644ac381849bbf15cc2ba857116790036006800b01ad346e2698dde9883310414b82811a35310660882851881513e1c2944eaf6b15cc2ba8b46af67480c90a842121955726ae48180aa230e14a8857b18c320f9abd7c351068e0b928d8c7e3030d466e2c89587030d4656051809f15910b3602093fc85870b34161509d831a040284cd09d233646540fe82152131466e84e821d040e42628cad09b0412464284ed09d232a07e41089098a32b46c40fd90b0a13b466c8ca820521394dc61c28049009a4dc2bd6c40b0bce13f2691c06f00e2348abd5c5ad03515e7e2b9857117a957d62b995f49a4309ec690578daf1a5e7abd4c5730ae237b2bd3d24125e15e9642385b6af47037c07190caaf3f5e7cbd0c28104f62feabcfcc8b051a303ab02c6a509c65812bcec55509815e6e29c8ccaaf330e8440257979256244caa189449a53135c2698d28af2b134c62842f587360bd2bc9c5730ae238dabc8c17b004e154c080578f8ac6132abc6c291050a0a5c5fa570d8a72020426b843684c30e840ae8260a5bf1d2c2d3970d0d2a4b7ab86d4772e1a0d1c3d9430782c20c1c0ca578b8c2e1acab64c1e70dc2) (ReplayFast.packedGroup 6 0x1e143249038a3bf12c478850e7a1ce3eda8edc7890f0e0f44c0546818a024c12001c681000620ba185c7870f0a192c185875aa3a7012ca6d51d181d239da8e4c4131fe947162ff842d271546d60278361069e46d28d7c7870f060b54bc3519fa33e3fdc25891aea33f5204995919f207546e609e8f2ea36b53bca4c824ea35f037c78351ad81ca3b6a8cfc4b51e0d46662068897113d463e7fc9006a2c71e243c383d12e0d44a6210805927ad3ac63c487850dca0954758511d89060f6a873c1431ead40e628b875a9f9310842168fc8a05317ec37486569ff33fac20a8eb69f7f3d1c0a28fb29f4f14fc2924f919f1e01947f74ee58f121e1c0d983cf0c4217da45dc78906c20d5c3c288bb1f0a3ea431693d928323efc37386f90c8a1b949478fae91770f443c48787036622ec2fb86250c8a3b949648fdc9dcb17fc32d4e81a08e4f647ec48bb8c36187c45d862d1f363e8437a93a0917722ec9e5904a91833ac4803489f9fee3f5420a8ea2913b17fc2fe8fde911f0e0c3d045c18b82144a440c8490fc23f1a418c3332cdd20b626886851d2120ae2ff841326852056316865a8ff30d64b7d47f39f1a4bacb7247cf8d7e4b5a3c6c4db018a1e323c7c3790d0e3a423c6c5910ae63c1233fc37f24c918f6c32863d0cd918ce1c4857f2a8118261d687b28ba711649d843df85aa5b4a0fcc1f91d01088e111867f219101563b1808307be015402680430b9f173c86d814d210d173e0a7814922b11736b1a820503f2427a02ac40d0ec6015404785cc81e303c490491e70846483202ac0f3018e18f4206866d0dfe1c0437380830ec6088c304867f096218ccc2f889700aa174c21585ce8ba747fc90091b50cde174a33fd1e708564832319d12f085644a2304c0c70c7a19b437f86e70106432487190e5112e12c4337909720ee016c2e9985f2151174e12f81ff0c66077c44f946a8b9b173486090db0846435a2e6c5cd086210ac8f845cda3ee109c90c43df8ec6031c04180f307be10342e6927721b5173e0a191848b9b10340638763010603cc1ef814f30ae020a224c147212d0f7e20683ed0447088c86d841523ed088e208841f218103c607891f7081e4862078c3f1082e03c2079c40d011d020e0418765018e03cc85980431f4d03ce041876501ca441ca6980eb23ad020e3b2875d23be1d8c8ec91d101e6020c8598ff9104e4c0c06f80eb224a475c25891d3028a45bc111807106160634949817f8296450a041c76502fe475c04180e9220d0c9631c931a84474c748d940838eca03cc3ae91d1007a088c8ed91df089e467401d936710621f0c30483df01060c940e04083a3be113c8ce803b26ce20c43e18827104618f40de94b7236611248ee948126d2474c030942f0a46020a224c6fb17fe511422443dfa0520c960fb94b72365088e3b2817f23ae03cc3ae91df23a2182437b847d07b220ac41688911152088c34685d30e560acc19296f523390c963ae87650ec647648ef91d10c1203cc0bf91d708fa0f6441588910dee088c34685cf104e4c0c31e902903ee46cc94c962722de1d5481c9858844708c411c94f7233905fe07987650eba477c8e88609018e18f422d866d0e021bfc8ed91dd035605fc88341ab890600d4447888082ff00f477293fd23a644949cd889d1f2103ce3b291d10ec647642158423082242cc8eb91d30962449477280db220d03c68f884112411020e8c7916f0106458a063d8530011020e01d94c48013184c3b1800923ee1d8c00490db0ec61d943349865001253d48ec40098012619419286130c1e18542fc87650eba020cc2d80c721ce427c859803b056e1734a6240c78eca184cc32985b2181020e04190e3085647fa041d85b0d0e1a1484f90c107ea00ec9194009b0ca184c30a86690eca18f43b1800901064714916842b0822618484f875503f258d4864807903e5020e3b180832a760022041c0090c261854041820b233d020e0418325018e1a1c342800930ca184c30a86690bf21d943ae863d0ec6108c208922301e21d54b1391b92392466444b8ee5096212bc880911d22c601848d7803505d6099431983df0ff2078a078c4110bf250bc46098512425031ec3286130c1e18543b2863d23fe46b4208806b03e648443aa942e8013020cc3286130eca1d8c8ec91d1085642ccc3287630eba1d9430791d90c2647442088423078e1dfc19286150cd217e48eb91d3233a476c8ef84b1112e50bc77281ab00761a1433f86870f1e1e34892916f095e1d5488383df00b6024c8ee93bd104e00248d987cf102a03cc0788265018e088c0bf4083b0ca1d94c2987f3010642ca3f9d85330c6619cc3287f30c2a1d943b1922d064614dc6ff87551b61070e01d81c2b0cf0c943f9951f05320a3c65d58658fe619a46f0866918a6618e14c8324b0b350bc8e94325864a199c3f98c6d065637d2a9dc6152a754d6603593ba864b0c9433486671c310c96192875d0eca185417186690c261d8c8ec91d130b200fc208842b23a64d6485943258cce0c946c7553b8416469a192c6690cce0c9470c51a18b1e5e94a9d48c18c2618548d3919f234210aca17909e864b199c63686670fe637d43b187650cce184c3f986690c2a230419291d9082210acc31875d0eca477ac31d0b3233a474c15d806d2776450a460cdf5064a47423f9c60f0cce))))) (q (q (q (ReplayFast.packedGroup 6 0x4c0c8e488771cfe474c7414727800a3fac10b904300b218d402d85ff27ae22921ecc8b5000a1b9c31a821700b638b43b683d91faa227432a8887260621dc7a582cd0e4e3a4a452c6e700b6086c32c4727860613fca6b43d99e1617fc3738e8f059a1db431a83c900b60f6430f8eb11d5e39fca328ff487b317fc02d85db0c364b2c0018eaf20963e849c5926f1d85000e2ff870f0caa222493f88a5238a0b3c1ec872700063a9a785c2171d1e0b3402d8ea31d6301fc6294e8f8abe1cec2b283f10a5e535a716c8b5000a1b9c39d821707e2016c2af8565204614943df8e9f1c5a3d4c283821b18a938b67e880050dce085c81188b50f7e3a7c02d821b0abe0fc439d85650a4a18d43c2941918ba3154443874110464e0c61a83011f2522d610b88b52dd529a6a4d8464916b06b47f58005042e38b42ff86e70c6a016c7e288b50caa221c981887714d2591a716c6e70c6a016ca0c8887260621dc7168f47059a447c7474e2d80b618d43739419110e4c0c43b85ff116a29a488f8eb694d30b341048f42916b019445a47bf80823f442ff863500b6024481586551112221c93f9303239221dc79594db1ea50b36020845925f900160028635042e016c82190531fd617fc166904d0dea19544439303096a4f8c02f8f14859b113c77580db096a3c52002c1ad0de2085c00285db035a18d439d805b059a22743b98655111249fc30f86c5a0ae3fac8e48f3c8c3f012ca6442cd87e2085c00285db035a40cc39d86bb0c9e18d402d87890f06539c3b68feb1e7a17fc01c86551112221c93f930307b621dc23d8f630d5e01d482684831dd6174cb2382fb1d6d0826020845926e906b610b9042800b085c3c48787036606b400285f71dda0824821876d042e1b14009861e841306cc3c387890bee004c0e98eed042e0b34104805b0de2293c22c8eb684131efc378897504120cbc46bc1f31f491efe10b807d0d8b591c3788974859b004c0e982b300b63f5481e870f0f7e3cbc169861f1d460b3481b844f2359187e22c808c859b01f4376964712e9001630d80050dda085c3789036800b085c30f861b0bf218d402d8005206e3f6482586551112221c93f9303239221dc9cd8f331eb63c2c07a806f206a521427f83031d4d00160d6805b000a14fc70c40058c3e17e40d6821700b6410c337863507921e1432a88872606225443b939b000a21ec3878f5f1e2201bc166873d1c5a1b14641845904aa3abc0f882091f410b3670f830308b23aba002c6350caa221c981800527c506b631a873b042e0fc41e4805b0abe15948118fd10a4a17fc166861b0c3e409c81586e90cde1c3c32a8889110e20bc98181ad10ee3e4c3bb92cb1ea50b362ff805b0f1215a43c3855f0aae1e0c3c28565036617dc1669027089e1abc76a847b006a1bc4a3283da859b1ba433788d7157a2a7439e9432842f29a422b82cd1d6218543c48787036619ac33285f700265bd42af83f10aca1cec2928fbf0a02141c7a9821712be0ccc7d18fb2842f080410b8f9327023eca7dfca9d053625ba7d1c34f06ae0f147d14eb194d2115c166861500b61e243c381b30cd619942fb8eed00265bd41a783571d621d941e28fbf2532257c7d182011f093efe7df8fa3842e257e4ba829d12bd3ac68168eb103e60cbc0a78fc29d630d841ab8fa3040225d4758828904de254a102c205271d29a61668fc90c2a03cc02d878906c21e1c1ab81b300fe258c2fb864104de29a47d250e784023e927e4c61501e6414a534c25d18210b3675b845b059a157c1f8861501e6593a446c6650bed1ef63de841b082a3f323dece9b081e3a4a079c63b29e1016e079805b081a53648c7468d8ad2155c24e844f093517667e48e9708263a4a0f1d1b51fc10736380866c83970d841a781cd03a6186c127410584ba3062077c7430cde4a6c45840938cde1ba4346405b80b61034a6c8fea80b706cc3c3878907a2016c2fb86450c4a476c8738425085a17fc206935b1d363a2c75584b11cf61bc4101888d1fd9016e8738425085210b4206805b26b63a6a02dc61f0c3617fc1e3835706ba12c402d805300ee01e40368e831d163a7c7538eaf1cf618b42578eab0cde09940498eb30ece0c3481c4093835a1c3c17885d91002078a02dc5db0962187c30d85ff078e0f5c2b4834f0aae102c25780ef0082012c02381cb1d3e3a9c7578e7b1d5639fc0bd8e77094660d428b86270cde120c0498e831d662cd46bf8a5900b61c3c08285d881df176c20584af0962187c30d85ff07ae0f441b08569069e157c1ab85570366023474f8ea71d5e39ec75598350a2e1ba4313866f1d060654759805b0e1e1ef404d84a301de13a40d09791049e07323dec5db0962102cc1a83570abe06541e881b30f7a13a41a7835d0aca06cc0d381a102e2040401380a7039a0ccca7547bd8b8e13ccc21835d0aca05c4054946c81df39ec1e383610ad239dc04d80350906024c0138a6901de1ef2873d21321ce3a8c206935aa42706cc30a9162a1cf10ac21383d7081a403c81190e72332484c7ab8767207e4ef47cb82f106c20d5c25784b1207609dc7838265010a3032909c76706c20d5c1ae831724034a3c75451998a32535a873c07d081a0d841ab835d1f6e439c8cc80772556146481f94110c9a555c258903b1f2e09dc783820505da099460650398f0e) (ReplayFast.packedGroup 6 0x73c7738ff51d7e0b4ca7e421d80b61944b2393d9110e225480f82090c4e00d4374866f043a1b1c166c25504ba3aa4745421d80b6407c01a86e927b2082406f8887112a189c337836106ae1b1c258928f04ba3aa477b4209800a401a01ac005200e484c01a9037089e3b6c07281cb80be3a8a01ac4af06c20d5c01a92010406086c745805f88864d6a01ac03500b60d841ab81b31fb23f7430d91db1f1209bc12e88b91822015c2218e92806b0f4402d87890ad20d8c2af8557036600d474093d90c36476c98388bb20a246bc92a904e806b221c41181b3006a411c30d91db1f3e3fb42588f0e806b221c411803500b30d841ab9200806b0d841ab826f00b63e9412e84a51822110c75b400580b6001402c805f04120874807862b0bfe198c80c81cb20261a0401a8ed3268a0b341698f29239249fc44486f50ca90b3610c8fae806b0014346805900be082410e900f0cc640640e58681202618ac02d85ff006a49fc44484830f06333c71b86870ca9072e02d844f0c36086c10c82031d363ebc7c78041280e187c0e5901b059a3ca2340c23100be0014104821d201e17fc02d90130d02405c33786e90d8a3b4c241927b00691b161048005043a403c02c80470436080c74d8f8f00d6021a340c209000a404c02c805f043a403c2ff862b00b6086c10c82030dea3a6c7d78f8f280e191c80d92cb1ea219549b688768cc7086c10c8e9b01223eba10ec00507e25f9410480050c2a01641f887890f0e06cc31d85f700261e243c3863b1dda15a42af84c3258e3e3c10080871d35082602c80050d1a1e243c381b30412087430a863b1dda17dc00994a30cc60d841a7824f01c63c5496390e727663ada331c7890f061bec357421d8412016433180e31e0e4b1c7cb8201043a3a8a331c209000a0fc42b4855f0986016496386630436087474546638406016232fcf0704063bda31ac7890f065cd2166c2b32b5d017e02f820987e20014bf2405f8412017c7ea86150f0e1e2431d92c71f123bb402c8201290a3a4a104c00507e215a4c12405f800a3f3402c805b0c56082477d805f106e222c02d821904361be47d48e930122227432a42098c5600147e6805900b6086410d82030df23ea47498f890082019c048938d113a3f8c32a8887260621dc104421d80ce521202fc05f27c5016602c8fea842f18ecbf24059800a1a3402d87890f0e06cc10e80590c2a085c23e82cd18a1016610e8059000a1a3402d87830c6a18ac6378c5f0d0a508a31ad00f08fa317a10ec005043a407a281d027089e3b5210ec0050d1a016c281863518a625b432f821d206d197e3c487870f0606cc227861b1db617dc33186ae8c6b11fc62f450380b20014346862b00b6317c26a942287b3412c2278ee6859b259c446405980b2085e002901e806b00d488e40599e7a001434683f10f121e0c10b847d00b2185410e86af0df65f9210ec61500b61e243c381b312da17dc320863b1f365204823405988fe11f410e82cd011e0f6476d8e7700b24b9441543d9889e3eec753814326fe3d6a166c04b000a0fc423182cd2dae0442166c47f0096021c0298171255e3b6a129d3b31dbd087600283f100b6314c1ec8462842f3cf4002868d12ce016c628804b07e21e243c381b3040e118c30a888c840f15a42af8ee1010d06b6799844f1d7d001e335947a800b016c00281ad040e18ac00394e7042e4bd4129888726064f7478b821d1e724a6498e8f1c843b18ac3404217800e0014a738f25042e05047a54217800e0014a738f252936052c7494007840e18ac0d68005042e0fc402d889d000e196c443930327ba3d2c298805b14d2314a003c207035a016c3158007255d081e0d680050a62085c1f8805b0abe159462984652936149c7ab850318d106b610b9043035a086c75b41ad800a085c02081ad29ce0244103821d04323c8210ec1ad01223f140a68004840f3edca2c81471ead06b60028217035a081c10e949b1ead08760a38fb6840f0f64797949b02823d5a0d6c1ad040e087402d862b000a4f7441a927f07b21b1210ec0050406051c7c24207835a010410e94591e86081c7a3421d8082001402d820929363d0c03283d91e2e197c1ee4209a8b23d2a0d6c06b2909001602d80050e4e08740d682091fa23ecc10c8fb3205a17f431593cb1112221c93f88232606472445a8f2b1d3e0b347c9929929623d4a166c065275e07841928f5305d213fc75e4209835a087402d820908b20b3475b862b2796221c98188b51fd50b3610484590e4e085cb234209835a1c9c10b8fc5059a081cb2382091f490b360d6821d0e4e3fac2e385fd0c561c84002805b0f061e141ae865b18b6317462b8889110e15ccc208f7124fe4c0c608839f074a1b1445a8c3516be012c75b8863011108760028217043a408c81e875f207d087610e85ff1fd50876393821d110e208c98190330c6a3f047ef88a5116a3abc1668f5f10ea1efa45ac62b223d18d6002875f20b50876819862b0e4e016c45a865b0e4e001410e875f1f85087610e82070c6a08243af8eb2916b016c7e0865b114b08741038eaf0f7f08247d04727800a416c3b390328c6b523c74543d980820b4cba34005842e0fc400286e7116a0f6431a90230f7e119231ac3d9116a00143738635042e016c3b684591fd61c9c7518eaf0bfe1954444888724fe)) (q (ReplayFast.packedGroup 6 0x401a078c3d107a60f3c1ea80f10b8a16fc2b6421987a20f3c10c84cd01e2120e1e785bd0b863fac7f3925685ff105486b4209885a5992046c21d081a006c009808d0a66087410490d707a20bfc20790c885ff0f3c86042098a6608741e883cf09060bfc43782090b72109c20d91e6841310ac10442ff843a0f3c3dd924505fe3d54760809d0cfa127c042896689070874042897285ff0f3c17f848323e114ce2998a84859f0b3c9274621b0423f1a299c4cd0a6621bc3dd939713324914760867d0c4114ce10e857b0b7216dc29885330b16163c32a46eb8c4a5782362c01b00260222346c9b912324e8c13a89d48d030e843c646638db216a406a95628cbf0df441843df8af62064760421d87be087454243dd8b8e16f42e1901d203e495a10ec01302ce0084523821d016e0f7452f865f014213c4887465fadc22a2a32cc2a5065a3ed217bc2a305ed0f7e1ee857b07be16e42db858b0b1a163c298865587a20f5453f87f5152d0f7e1ef8a5f148e0f3c43787bb248a3d54760809d0cfa50821efc3df0caa21bc241c7bb248a3d542418ec08cab0f74523857b0b7216dc298858f0b1a162c1e883d5094a139c32a85250e9a5b8455e4655adc22a72281c3d107aa24dc3fa894a87bf0f742818a4709ce086426f83df14be15ecaf080a10fba1eec422886f090e18d62a585b687bf009400d801300420f7c53246258142541a310c7bb0af6059c83681a913ee0cccc0d45fd8142297a281c3dd0a0517ee77f8a5e8433140c2e282188a070f3c8f8421d89d608721eeca470a060f642a08a8487b3140c298857b07ba0bfc1ec43dd8a0614c42bd83dd07b321bc29f83d887bb13341e787bb248a0f721ecc3d90b6914b61cc83be8a071334252c3cf07a2118421fc01b0026021a10ec57d04390f7e2f785e90bc217ccb708aaa87bb3d54760809d0cfa127c52f43d98b1e16342c584cd07a20f4c55484c10daa136c54e42ff86f61eec922960d1ea90b4e269892a859f499c76042cd8e42040cadb4253a7ea21ba10ec3d3079e567c24e867d013a3cfa10cc3cf1fce3fac2df9256842f0e040cb9741124a4bc4502420987a20f3c218841f23c1081e17f940083c719c433a827283bb176c2f286b283975a749cc41ad85da09740ee4105820e2b7a02fc4391dba05ea02dc3790d0e15cc3cb403388fe00ca02cc20b23a9013e33897150d5d010601d82ce806b15fc447402d8c9221fa001c5650abe1e1c3c4805b00060f3c7f086211dca010402c804f2016017c7d794d9116600d48078219020a193498c864b1fde405cad8901b0a4a1bc40164105820a14b40a78e9a820b3e3c10c8fef1f224eac45c901b0c86405a02fc0590082013c805800329260acc77286211fc2016c16a861f203222cca6a8035201e17f402f90170de251fc18c834f0f060ccc1978c6d1cb62d146fa8dc904fe0decb72972f1a8d017e32286470c863fbc7c8805f203500d60278035000503ce3a88524809f000c0278621256d0166020901f03c6000a020c0590081017e387937d264a1caa020c0eb00823a9c22791d0808313340018ee50c4a188402d85690abe06cc33e80eb0082016475186f30bf6017c74b84c10c8e3a2c101944680bf3a8c1b0835723b6191474587071d5609bc101810480b3133402f8003009e081a020c003099a00d67729213042d00b62808c748007000c0758034800b1bac9d34003800a000c9099006800700140018e970082021c01a84cd0ad2157c7704003806a133434681b30006072c0168ea71d26113c30d8635041239dc8ed86e70c4e06b4745402d80da00b402c820904a600b402c8209208e17fc01a84cd0d1a11fc6db927f11121be402d86550c5a03cc7cd420987a200d4266868d0f121e1c0d9844f0c3618d48ed85f70dce18943228ee31f3e06b610192b880b30f443c4878703663f647ee861b0c8a17da016c035005a3f6422780e91d9900b631380350dde016c2ff80590caa222493f8db704120f7401683d929ce06b2104c5690abe155c2b28502805b016c31380350dde17fc32a888924fe36dc03681b326ce0004129844f0c36476c0168ec680b301b402080588397000c1e88035099a1a343c483610f0e0d5c0d990371faa113c30d8edb23b617dc23f8f970c8a40ec137825d1a6d000e02f800281e73aa436c8e3480b3111c0464003800600d47518eab1d26016474592b5097a39ea02cd2c701c639ea001c03500be3a4c23e83c71d46189c37586bb0cfa1334346805b06c20d5c16687071a7a318c02c826f2c8e01cc9c691af1d66000c757405f8082517a02ccc630d760d841ab82731d5234f412f865e806b001480f803500b2017c0e58ff680bf18549098e9708b603cc02f8ffe80b308249098035203e016c1b0835700b248048cf8f9680b3484c10080591f2d00d61048035203e073e257905280bf010435d85690abe4ff42654035a03e082402f901f0412189c01a86e90bf6016c1b08357039e3a4c10d8659110e208c10e92011f11087612e84a4839f407c1048627006a1ba42fd867d00b606ac10e81cf1cee0f7c7579465078e189c02d93670006000475988bd24fa3a2a0e7c05b0bf606ac31386e90cfa086c9ec888924fe073c1ef80df23be016c0188ea508f63bc47fa82d309623bba169c05b18a610fc9af8f02839f016c1b0834f049e) (q (ReplayFast.packedGroup 6 0x1a045484a0f8bfa2a12495c3d3079e1614059849c87ab318c54286bb0bde17a42fe86e513ba283c1ea8abd147e0a644be43d594c6318c54285030fea0f441ea9555074a234c3f48847030e046cc0a892b1eee292a495c3d1074a318c54285030312030446683d5030e046cc0a892b146e607c54e492b879e0f442308c63150a140c7e5892b00360f4c1e793b30939298e49f892105322432507cc63150a277428185fd0fea129452b8f97124a0e94aaa92d711a615d43f4821711dd27761e883d30b520354261492b98c62a142c783d107aa24ac1d28187023660547bb8a6291f71ab4bde48db8bde17841e983cf2cfa127424f886b8b061ac2346c22f0b1e4b5c2db8337074a21bc46d93f51255195626d8fa28bfb2854012801b0d1a16ac1dc89fb13ba586497382752a5a065c32a85832e32008400980b711f22a2c26d8a7f0bfa048c50745fd8bfa43f232aca150d1a0ee44fd856f13ba58642d592e704ea009400d952d032e065447d8013043228645518655010e25e42c6853510d627f419984b52cd123ee48088fb11d6136c091971923052776514829d0d1a0ee413a868d2c32285434683b90b56009400d8139032a28dc06a828513b93e86c0f92432b9927562b9984c93730df4744488b8ade08bc0af92568d1b222c2d39461075a09d47d485a728c2182439d9287075a09d4aa48fa11116164434689d51372490429a8121073a21b42d985471ef53ea67d08591142a1e142d680c507420624920886d0342125477288b50b6639443408a8a911716b40d3802500360eb413a81350026566c48f888b010e243403f90969f47134c5364fa1899a3e6a346c3ad2b364a1c3464f9f91d208644f14f9b8b4e0f4400d83d300424c342604f9789b6135c5274e1189b638427c2c3d1079e3e14abd84131f27108485b4f898ec63da27c2c3d1079e478410492049ebf0f4c1e786ff0df65ee250ac5a714293d6e29a87e3303d3d4e29a812123352856ab283d100360f4c0108a149e974bac1df4bff9e1a41d250ac6d509963d6406b49fb82c23d2a4b6c3bb2f55254e1dc827480b3083c02c427d84fa236a45ac5730ae229ca435c5b30fef49e4ad347e38fc616ca24ac15f0b0a495a13ec219128908be2ba857111e5062e785818b004217bc786822f04fa1254bb087f6892b3f5c1c7815f0f060b1c24a47f7871e057c3c180250be60ac424ac3c106c909f600d95450026161c7eb8f0d010e17a40f8838f07a200941e795f3022a05ec24a827d29862ffc3b4846084fb253c4a9827d12e9062e78595451fae161c1c7815f0f0617bc2f485e1004a006c00985f30d66065c3fb817b012e3d4cba082b1252e0d941d68087031621ac4a9828912e9062e00d802502660f443b4875d0a5625b414d88b5127e285455e89dd13f6062c54e486b8036008406b886b053622d27a9d545071e161c0bd824702be2aac1e093d4955757541e247f79e1655142f785e10d663f5c1c78171004a004c08a87f705ae2aaa785c38f0b0e3c2c0bd8025002657cc08a4f4b8f0a59fa7a3c6a12a893d0e05c8f1c9e730e34351879e9c5b160c7164f33868e5712797c66b2b713caec0f812102a93c9619383be9e3b04540bd4e9787a60f3c3528e969e2f1ceca5f48138d46557215ec81305791e6687a90f3056e08e43cc4f1180fe41ec0fb90789e1f1a8c97f4f0b80260084c2380b91e0f1a8caa24f038ed21db48584efb871e05ea77bc32d28e93b8e1be8ee29de31cd4777c38905c10ece15283b32d1d3b9ec038421085a472a772c78302be161c92b47d98fb205b2771c2a5065a0b82770c8f3120a17bc2f08013079e008405e86b711c6550c34588c723fe4454423847f0b713b6e1b795fa9dab0e9c1864ec78cd61c32761d2790b7102964778a41014a263275fc21915213af61d197fc8ddf1bbc92b815f069a1e84758ca911d57086447c48d787323dc2377c8d70ddd3a9e2068ea587a2401c1e7801b002602247fc48d780063e041a7835d0bd2006c46b89f705be0cbc3b7904312da07cc0fe8fa491af000c7c0802500260acc15d81151e791bbe1e78feb00063e0401d83d1200e17a400d87f518c640cc9b38827150a4c0c29a8a7f064a1bbc46b4e9f87a60f5482a90570ad93a5e2c280b30945140e2c5858f0b2216342814e8f876658b2740c4d30b6d39ee08d813d032a03040764e778db24b5c1d189be9c5b0f4c1e795689b6f08644844c63917a13942524c519482293c2f785e107a60f5452986af0d0a0604826856c986b006c0099327022d2aaec2a824894d316742e44a0594f2550c4d8497380063de481b9047208a3b7a17dc07f05f522f63fa8a46917715fc2c088b994a6086447748b5927e03144ee48a5929603144f3489d913a29b434589a6913b1a143438992912b083c0fb91be911f0ea4987488d879e2234208841d23f922361e883cf23ce10a490747f58026103400d80890fe9222e08f8123126d21debea841f086a10ac8f248758822107485d48318b4e182240cc21911e51fd61e783d104451efe1e883d5290d1e3621490c68e4f16441ce980c8ddf0f441ea98388cab136c55b45bf8afa567a299c66f24f508762cd94488433087404680f184320f441e983d501e20f742de85c3081e400c803856c81e308641e8853301e240bc20890028a6708641e890330822) (ReplayFast.packedGroup 6 0x14c4452979887b305e41ec88d30fd212fc4a294710db2278a25fc3d911a61fa4467924502f215cc3cb8379122651c436c898287b3163c0bc86bb2aaa1eac1d186d91231023626681791c5a19f4352808d07b2065c43584bf13560a4451e44bf8ae612fc3cb486b899a05e4716867d0d4a02341ec8197142a22fc465886b136228fc13c95d713cd21ae0bc86bb0b1e1ef63d5839907461b644df44bf86de0de44c543d982f2285435d8909120a238c2c7857306f21b643cb88e9117e0e8ca94408d82f21bec35284cd1c5a16b40468179142a2b0c4d5858f099a0f441e784d714a6117c298959687ab104c87042fd8bde178443586b284fb227455b89ab0d1229ca135c94f12ce21a44bc4269946e24c20bcc269141e05e2134c17907aa171c7cd85c313f505e635d85ef0bd20f441e986e504aa05e44ee82fd04fa09ac1ec8231125612fc542859b0afa16fc261867d04d2227c0149256897f240449f8abd074a15d496b43d984d617a42f786e502f2277413e893f157a0f5429886bb07a20f4c1ec84c30b366114542426b8bde17a40bc83d307a209ac1ec84c304fa168454e86e513ba24fc55e83a50d765a6caaa43d985fa05e42f785e107a60f3c25f88db2f723b94358426b8bd217bc372817913ba09f449f8abd05fa0f641358269247d0f66495890107a20f4c1e788cd0986126c2cd86ad150a2adc1ec8f9684fb0bf42f485ef0dca05e44ee85e107a20f4c3de859b0afa16fc261867d04d609a401492570f061ac4495827d247e36da44fc00307a20f3c7c78f911f9a3fbc8d1863903ee00ec3068ee88f7b0bf42f485ef0dca05e44ee83d50a621aec542889f0f7a24ac14a89b0913f136c45c9845113d22e61e983cf11b616e443688cb2aaa23ec13e489f92560a5448947bd87a60f3c46d88fb1b6d17ee3de8f4c85fb05e41ea82fd0bf6166c44f801b0026150404488b9149e290426a83dc91733e1426784d914d9227e2f485e1113e1034336489f8a8222ec62848938006092a2fdc2fd02f217a42f786e507aa1aec54285ef0bc21abc4ee85310caa407c80e85b91f5e069c11285e100260ea41bf83c5049650b40e9456187a20f3c8f892090826487a259d5792aed0bf62f785e90966166c54284bf0b42162c2b085510dca05e44ee83d50d7614c42f785e105fa224c1c6838f0d6608bc3ce875f0bf5224e29887a10ebe5f042fd42fd8f0617bc2f485e100360ea41c1955d0d6608941b283c504da0bf40f945fb87a216d443692411196224c55e8a790bf613449044893affa555449045fb957a28fc53c894b155216ec2688507244912ce2f485ef0dca05e43c18c3524ae15fc77289dd034105e61ea85c709660f5444f8179081a1b1427985fb092a2a1426685310d760f441e985b910da232c6db858f2b0a1eac1c8839f04fa5c642a1812f1d5628622fdc3d507a20f3c2c1925720023ab44498e7882f3227c54284b3099a0f54298817909e6125445c85b90b0621b492b816114c505e644f85ef0bd212cc37283d50d76137c0bc84df150a133429885ef0bc216e4436886f119649142fd86af14fe057c0cb838124ae3ebc0bb925c94ff36dc7e4858f0f5624044798905066e4e722fdc531150a16e443787bb10da232c7728a970b1e1eac19b85fb11f105e644f8a85096613342f485ef0dca0f5429886bb0b7221b443788cb248a05e477281a882f32a1444584cd0bde178435781a91f76057c92b817702f24974502889d0b1e1eac19b8796913f2a1425984cd0bde0f5435d85e10f060d3c1b08003113e3a9c0d48a7f11161abc7df489f913e2a12752c40d0d8a176244fc7830a6217bc2f0889f1d4e22e426f86af1f923ea4770489f899a227c26f8ea514fd227e3c185ef0bc21abc7db45d98bb2227a531c3d107a6295cac2892492430e64490488b91161e0c45a43d598c60f547e081a88f7f0ddc11d816e87ab3f041ea87f50f7e298c26f88ee94c71efc1ea87f50432298c26f8a5294c7318c54285750f7e0f543fa87830b06298c4fd84b3096a1b8c26f9257138624940628f1294c7160c3c183d5099a318c54287f50d7612cc26f925714ae058496b83a512491efe7e083d5099a318c54286bb045e298c3df8fcb0b6e21b443788cb0f7617ec19b87ab152d3f2e6318a850b1e2a5a7e4c219045e13346db8a7304a7163c96b85b7066e094a3dfc5e90bde298c37283a91f82318c542822f07aa133435d890111e624242c792d71f920cdcb8c882d120a0e0c1d48c63150a08bc012801b0b1e16dc43688cb0f4e1cec3df971702713f266318a85099a1a326dbcdb715853f061ea84cd18c62a143fa86bb14c612cc7728a7f116a3f047e1c197152e43b44984fc187aa298c2598c63150a3b9435d87f514fe22d42668fbb14520dbc7e0889d152e163c7484fc198c62a141ea8a6309663b943fa85ef0bd21b9453f815f1f82495c0bc81770bc21abc92e4fc198c62a141ea8a6309663b9435d87f50bde29fc45a85e10d5e13341a7836100063edc7dfd04d1f76092c44e4fbb947a5fa45614fb7916a065c7d48faf0b6e3ece2c7859112953ebe436886f11964914bcb9555140a2b0a7d4c00306c20d3c1254fa387a20f4c4d89585122529fe77284cd09be12545278a5314ae0d3c1b080030b1e1e3c4c680b3049128de5458a37139d298e6318a0e946f)))) (q (q (ReplayFast.packedGroup 6 0x48820d5c1ab00260b4c2f081d12346004c01080bd2b76443a135d79d2ab906ae0788a85142a0b4c206808d0bde17841e88013079e008478586b7017210fc230853103a2468c135820d21a2419485b90cf0c0a06aa135c26b0b1e25f2169c3d1011a131406083d3098216a42d3858b094a14c40788a850caa0b4c2768f0b116a120a276c0f10341120e40285b5074a21bc561924514090f76046870a807302341e897e50f061e14078848300721fd454283dd07b3133426f898d14a60f6452b43dd8f06120c2f785e10d620f7401c87f5011a14ec13e89728907139c27180390fea1e0c529898d07ba17bc2f086b70a76290434585be87bb0d3c2af83570aae1bbc3b583c487b3163c3c78a4e8073157c2ab80390ed21bba01cc48307ba1e0c2f785e10072138c3584039890611ec1ee855707a20f4c1e784a30bb23a9423d8003011a0f3c01c8fdd1ed63f543748239134e13b44c64039800602341e8853300723ffc7b786e90c4e0f62299c605000640ec7ba86ed202208e42994039803618ac30280030dea0f6401c94b30436174c7434039800600c401c8e872e8a3c622ecc003011a0f441e78ffb208e3de47ec90370de2083c318803b0c1a104ca594483890602342f787830bc21adc382834f06ae1dbc1e245bf879e3f641e88ffb011a40dc20989728a77004c01080b8890717bc3c185e10d6e09f4826447d8f8a1e5a1eec08d2fcd08761b0889282f3106421990b481e30234446821c81235fb48d1408d811a2a14048819d02f203c40468a85012216040af86ff24ae318c1e883cf1fd6401c80f840f0a8228820bcc0f1011a2a14048858102be1bfc92b817909e2176451040f1811a2a140488199114a0e642fd86ff011a2a14048858118c61aec2e380f107ba120c377872108fa22fc46587bd2aaa14ec492447d86de1e4c33e847d0b7e297a37fc08d150a16f463145fb812202345428c63103202345428c630a7a15042de8aa314a6023454280910b02057c1e880250036004c1e792570bb206644a28135011204842fd45d982f20f4400d8013079e1bfc04485d8903316f477246ef8dde3a7a048c08d150a02442be817909de16fc35283cf07a659f424e409190d623cc048881914e522362e38c62812323ec435808d150a318c2f785e100260f3c01085c30b7a02dc44686b72b92495c05083cf01223b7c23e8ecc91f721ac0468a8518c6004c01088f30b8616f405b888d120a17bc2f083cf0d6e238cae4868b01463b7c92b48f3811a2a142748178911b006c08b9257069e0d84001824890d702345428c630b7a170c0bc801b002600843c1951b24ae02f408b47bdaaaa1eac2c989368d1b4644100909a8123318c2e38c631da23b4c2e185bd24ad0236048808d0d1a15c448f8a228d1b02443de44bf804a004c010838f0b0e57cc7838f4281230244452858f011a05e435d886b097e3c2c0cb88b511f512fe4358091114a163c04686bb045e1a3496b85b7097e0e8c43688cb0b1e23cc4f18197043223a225fc197012222340bc89210df612fa490c383309e22342d681792cda1dac38640078a621fd40038a468f7b0244452858f0f7a16da48fc091114a023435d97c12fd123eebd288f3aaaa60dc3d54091811a05e426986d9138e02441428a228123134c04688a502f21b644e386bb0b1e0e8c3d588d30fd251c416981970d7622942c784d3011a05e436c89c707461eac46987e9119e1eec484888d07a2004c1e78021045e02dc47982192b3223ecbfe947113260e0c29882d30d46093479c8461075602441e2490989a6135c52048fb89a629ca23fd0f108fe44ca452c179142a2a5a17fd1f105fe4822446c179142a22344528a3f0db20a144f348eb94f228144d88ac31f8e551448447bd82f21aec43688cb0f792296446808d02f21bf445284cd0d765fa473b488d911a02340bc86fd114a1bfc2668a150d7623bc47d858f25ae16dc19b83a5073e21bc48f8a090f76065c77f88ea91f7248447d894a924323bc1be85e90036004c1d58197078a36dcc27897d010e07cc16a891980fe57f247dc59111de2874bd385b691df0df477b48bb84724402452c8b52a8a08ba44fc4cd0d765fa2446c1790dfa13340468a150d7622344529545045e227a452c179099a023450a86bb116a227ebf48a96911b227c0bc86ff114a14c44468ebf1176023445a81790dfe133450a86bb11de139c52b48ef8b1e4b5c2db833710da21bc46592450f4e1e5439d97529177023445a8179099a285435d8ac3147a24140cb90ed1289229644f84cd114a227410c89fc91730e7c96b48a5811a227c45a8179099a285435d88f91f8628a244fc1790dfa551447c89f702f2133427388bd0a62227676195a690d71b640bc45618502279a25fc01b07a2004c1e780871f0a118c4b1849b8502270a046c08d08f605e437383d107a60f3c25f8f5f0b0a126cbdc849d23e2482490f85610c560f6422791a28bff0f441e783d4897f05e45ff8eb08937138c0bc43d5810243041ea90c887b317fc01d820f296502360bc83d3079e1334716808d09365ee40bc8a151b6e15bc26681790d760f6426b821911de001c36c85311d7a23a21ecc4cd02f21aec36c84d713c6294c1d197fd0a62001a046c08d02f21bec352867d099a38b450a86bb07a20f3c1ec8ac30ae6135c52b845f0db2) (q (ReplayFast.packedGroup 6 0x1540d68fa503f20a0c0da90330f12410c2148feb005a1dea0fcd0331f8a07e40da828323b617e444b830b090718443ba430b9f8a416c0018f810416410cada88890fde172c97b8eeb26fe3cf2141c55f0aca0a0c8dd9033200e078414180031f023f14105830b20b6140462a4283a0663f140fcc1471ec5078600381b50f121e1c20e841120863fac32086130bed06b681980031f023f1410581ad1ec60a0c803946303f21fec3f781e08507001c7b180611f8a0bac1ab835d03ae0c343c48787050619242418055018e280c2fb4483a066000c7c08fc504161e24821877b1d92256443f8fea85073d8c0eb903300063e047e2820b0abe159482d85290a0a520a0d6c1d71f8a0d5c1ae81ad0ffa2194141889720b60c3c31b82ed0ef2001c0018f8104161e243c392370c7e13fc3a1870f20ae18444ac85f685073f1481981ad0ffe20dc3fd87ef00063e041059007263a07860018f81082e1074208901f20863faca6986b51dd606fc82641ad80063e0410581ad200e18e49c18ffd202a0ba412a88a11e2906b60018f810416225c82d8637035a405482984bd1e2901960018f810c021e1c3c28315200e019430390530c86078414182e92e9a3d8a21fc35706ba1cec187930087bb000c7c0820d03ee3adc9ac8fa487b30e5c1b68575301205ba1e9c3271f41059600383af044a0a94929925102ca60fc39480271a465bf21e7c4052b0504160828c2685fb31ac29a8c6884fb5f1c6f9421d800e186cade40f1800e219c08b4013801e4d42003c00701e22a12003c3cf11f20bf400383d3053a2a2a003c2fd00262a44be78007052e257a003c21d0bfa2a5c13e82fd0a62001c33584cd30910bf60098a28843b004c514821d0bfa0a5c4be421d843a0a4417e43d3871e579c25f42fd852e253a10ec013053a0a5c1e983d902be0e2c17e97df10f21f2c4379245073225e42b9836f0f2e3b6c1df867d12b60c9c10e925312ad0f661e788de87a70f3c46f8f0712e90bf67c685b905fa22d21e8c5751f1a4bac04643cf8b5a004ca26426989b616e2129d45110dd08661b48f248357141c82d418b8b3a1eba046c36d0a5900861d28f770a6a5642009c0f10042068401080f1150a004c0d5818b04d100860788a850bfa008400980f1150a02341e884cd27d61952010ca970042094c0cb82191e1a06ac1e742198026008448082191e1a2ada129c25300262a2a129c3d304a61afc4e7425387a603c4542858f0b52222c2db92d710de0cdc1d19245138e094c9ce88e90316278a1e9c021011a588a1e7c0f1150a136cc158db7004a3e7a17ec4cd125500e61d3803885a70cb495f422f8b1e4a22052c4db004b0e8c3e7401b875249a2009c01b0bd200841bf974103564a5c0788a85011a004c04380a52cda3a5c7838197116a009438594c3099a256c4868217823e1c9a012c5e90bde00840d585f30bc202941bf80f12cda065cbbe801b2e8200940998a85142a3ecc7838e97116a02341e8866b121216dc4369241042e1fd402a95830a85029600d8013010e17a4010837f2e8206ac94b8a150bc20ccc0e980a5045e1dbc48c422f8fea3cbc24d40a58632006c009808712fa256c4ab971312de08bc05283cf12c508be29f8f2e835700841bf9741011a17a41d482252971022e2c78e808043008404588e3051a237a045c02101e22a1417e81ab308e285404584cd0036004c04383d3045e163c7d9897d0cc61582117c22f0b6621bc3dd82d313310f4e2988f2f04f906ae0d5802111c60a5448041ab81e22a14010857507b221bc3dd886d248255fc0d583d30b5606821e9c9b10b4216a44cf82ff122506ae0788a850aea022c26683d910de1eecabf886d011a4b9c4d881ab011a0f441e98fa301aa132a1ecc0f1150a022c266808d0b6e16e42c5853125ce3f2a17ec0211d610b4e7e38a5e84fb14c445e4039865a52fa010c0210b0e3c2c2f785e100721accaae403980423b942c580f10116133454282fd0b4e16a42d08543304e1fd42dc8a57124a292c43683a502425072010c0210072231c42380f1150a5f3c04584cd032e16dc2dc85310a0500861698020814b17fc4b140398bde178435b802101e22a1450a97cf011613340cb97970b2216dc43787bb11d62a14be784cd0b2216dc43683d107a6139c0529584804303c4542808b007217f40108495150a137c1ec85a10a861fd2010c013004202e413e85ef0bc21ac400d9115010e039487140a5950a5f3c2c585a10b6e150c43787f5248a02921e7c76f0fe90bfe1d28f7685fb137c04542d389c6022a135c66b0ef106ae2c785b710da21bc46587bb2b32269c9448982817b546402d40a5931a2904aa18a528117029404585ef0bc20f4c1e7826b017a06ac46d426b814a0234a4641abaf721ac41e8801b079e3f5c9d984610ed2118a05ec3d3079e127417e849e814b291c0788a8509ae1b141e883cf05fd022e0788a85035624240d583d10036004c1e7826b014a481c8f6808b219e105416940a583560f742f785e10d661adc78580a50fea0e0c04683d10ed25e743d040a58026008405e80a5221d0f762f785e1087e0f74359443f84d606ac1e883cf240e47b490d841305a729044c68013004202e499f426b8cfa0234384867d011a0f44135827c835717bc2f081ab0d660b4c04683d104d617bc2f086b304fa) (ReplayFast.packedGroup 6 0x5154826409380063e04300847b091e413411e809280e3000c7c086010066017481985690aae3fcc30c92db209a11ec0388eeb094208f40df87f11122024c0e7407180664b6c0388491203e10cc75b806d276101c60018f810c0200cc02e903300a6416c01685690aae01c406c8f63038206b479e8ff30c324b6c250936b276205c475b8113005e53b20e0c7ed0fde208c444934f24aa3e9482b81b50c3a476a0d6c0031f0200dc3b6905681b30174819803300a6416c01680031f0260d42ed876d1fe6415c79e9255256600da038c1df1d6e03647b1966100664b6c258849100e10366019805d206660d42ed84b1110601c678a80d91dd500ce02e903300a6416c0168feb035a00cc75b80710ede410c0e091991ec5070631480031f02183401d813d1e7a196c444927f0fde0f6c1fa81c1014608c415988c31dd501c60198eb701d6407a019c1ad1fd601b4038904303be407c0018f8100664ec477541df80da000c7c084af2762414c8228eea835b3fac0d69043085a109475b901f00da4ec477580db09623c520d6c05d206601e63b7802c80e3017481980031f020d3c1ae806d27761da479e82e5089a415a02ec05d1fd6314c215808f1d6d019602192fc80bb014c02e863f00e214c47b1814100f10176298805320b6000c7c0855f0aca0194821860100ba56d44438823035a3d8c294934f1fa63e920d6c05300ca01c60388eb70a62052c03ccf3d29a21dc2038c07727890176029905b00ca410c3148531005a157c2b28435085e3adc80f806d095e1ad4258840b20a6413478a852920524f6c4438fa51046099402e81de80cb001c29887890f0e184c2fb83eb1efe258429c897080a700b418c80530106410a029c8971ec600b43b3903300063e040298eb7280e3e940fe862d00c201942178429203e3fac25786b50962414c8268f150cde1ba413293c880cb00b40298eb7280e3e940018f8103fa01b4300881511121fbc3b09057006e06b2029c8971ec600b43b38145206500b67e2802d1d6e01c4821805300ca401c44b81f880cb000c7c08601042200bc2109343029e222481987ef00f1014e0018f8100e2410c300806500a63f140168eb70422416c314820503d6401c2109343028605244438f631e7a4c0c07a940306050816038905b0ee6410c7e280031f0200b475b82111f4a081421f87fb085a1fbc7f592f729a23cf20f5c0710ef201941a7864d1fa64a14c1a853d2cde3bcc0d340719f8a00b475b8071029e40ca038c0710ec6416a038c06500a63f140018f81005a3adc108802f0ed2415ca6287ed104608147d2864103e501960328071200e19340168eb71f8a050c0a78f63306a40ca038c00700ca06d40168fc500063e043c483610f0e0d3c1ae8071208619042fb86110c26183cbe690571ff2413412582b70472326a038cfc5005a3adc03881f880f30c2c0e040718c56000c7c08601005a3adc21080531f8a08440179343029e0524444888720663cf43f7930301ea070418182b309fe04d42a18199022501961748fc500063e040168eb7042200bc1ab835d1f4a0c3c186889700f1014e7e280031f0200b475b8211005e0d5c1ae805305d201940388fa5061a01dc03cd00727061fec3f794c5029e415c819875d06165b44821407180a63f140018f81005a3adc10887890f0e157c1ab807100f201d40f581e51e2a06548038eed0416410c2108c11018a2d7a105cfc500063e040168eb704220d3c1ae86110c265f3482b8ff9056e308a032c35706ba0c3c03a831080a73f140168eb700a601d40fc4053800e014c00c8fc50f1215a41b1855f0aae3e94032905b0416401c03b9039260e3d8c81980c70ef6187417590431d923faa105cfa50c72019482d8fc500063e040168eb7042200bc3c38785029e40cc3af9057298a1fb44118ffd27ca3d8c037851b1e2a1d6c132864320a501967d280531f8a000c7c0802d1d6e084401782ed26421fec3f794c520ae082c03b900700ca4fca105cfc5005a3adc0fcc1431ec501969248ff8805b3f140018f8106c20d5c1ae820b005a019c03580691e2a09b47d28f63061a096c1758c0c805b3f14016806503f2000c7c082b70ed2415a0fcc065005a000c7c08fc504160d3c1ae876905be309a032c007005a000c7c08fc504161e1c1a7878506ba410c1418315200e18ac18582b50ebe07e495d82df203e3fac37c841900ca010c6bc89ed1f4a124c386875b2e9e4dca185c0031f020adc3af9056856b001c821802d05060c54803862b00063e047e2820b069e0d743af81f925760b7c80f8feb0df210640218d7913da1c347d693728507410c01680031f023f14105834f06ae0f141ae905b0ee64d8c7f5828306160c4415a92bb200e1934c1a42b580063e0415982b51e7a00fc99a430ba6c63fac31480031f02082c1b08787069e1e0c2418f3d007e0c2c1598739022a185c07a904d04963d8c11c82ef064e32aa185c0031f0200ec300836106ae0c2c0e0448380063e04300820b06c20d5c15a92f706174aec3f7900711124a1432b928f0df2407a141d05b00063e047e2820b069e0d5c1ae8fa5061e0bb49dd8f3d05ba0ad460f41f980063e04300820b03f21fbc444865710561bd47f586b5209907e60018f8125ee06b69dd8f3c805b06b47d2802d0ef20a0c0da848323b500b60d68fa503f2))) (q (ReplayFast.packedGroup 6 0x251c1e98aa48feb0e5c1cc89468ddf1fd449989d12b421bbc50847f5b03e242a3f8ca390fdf0a5c4bb47ed81122a3447a89f3033e28942f48a930032008cb0c952d0af641b43dd881d06ea59ec76d83951de626da3ecc1b503720ec40978755062d1f3e1d7970a8f8b12bc29547c3850a26d23d1c8f5020e27ca396c72d0f46452c21391448f47105420d91468e5b420483f840f210502263d180230a7a004408a8541003227cc52187c5125a0224040819911ea1cb408387c320bd1f1653d80190bd6102c011817d024204d452185e300220fb400c808901024234847840f0b8e42423d1c7a3071e15fc0088023022a06740bd87c5144a0a7454347c58022007ca8d95e701711f0e04f80a1132a3c3452d47a391ea008c008810f0f4627ca3dec4eb0b911e8e7bf872d036e06cc3d1809f014226443dac38d04911e8e396857f0ba6041c00880190112417c03f808112c11cb6008801f016a3c34396475f86e659ea3a9c8c90f960862394c011004606e40d996448dff057c3c1838f24bd1bc64c2810711c11bbe1d781b5036e5c2a36fd763061d1b6e14681b5036e0a5c140829b131226044d283a92b9519ee4a6809f11b9154634786db0f6a15442ae9281069619ea36dc34706a64a042aa867a843b0ebc112827302be0e2c1b282ab055a087405380ad004d1b36c0b905d20e2039487546cb8146028457d46c58d6a42448b6814922691ad635a9083028644fa35ac13f027a42ba359c273042209b2358c0152d5d19fe33f886e8d2321d485a466384e65b2c1754015802a002c05b465b8b420fec1fc4657a5d6086232ac4d70b7118e61428d148c6314d42da455f8abe1eca315c4f9025214a2314c01d002e001a313c5351f0d18362cd852b0a5212bc2a985c88c171644ae0460788de0e3c2c386ad24b602cc9f88f9524e9181635693ce8bff0fecc0a45ef8e9a1cbc12285ee8bfb0e6410c421d844a09b492e821d0491033611280a7019a554a2fdc59d0c1117de1b687d9011917ce92085ba8bdf168c3d745e9873217861b4857b2cf517662c395451fae1584bc545d389ca4f020aac155030d091636f86db037d0906120824506c9172e9b2934a8b7f106426e884b27c515861c6973b2a3e4a0434b81be8abf190c9408671023114ee3a78faa8a6718eca13451b8ce219140df45038a8219ac3b844bf8b2e12fa280c7d7117e13b21f1c3e3015e1272276cf551d82027433e8f44897f0e9492088cb1db21eac06086bb1f390d761ae8783069e000c16e8738894b16448d885b2839b183c0e6449b809210e41f7861d0f49001e00397ba892f001cc1e4495800e513a247c0072879120e003950c88fb001cbc8444d800e56aa21fc00725bd0fde00396be87eb001cba843eb800e51da1eec00726ed0f6e00396c286c7001cb3b4325800e548218ac0070d950c360038f088617001cb2b4303800e4f7a176c007092d0bae0039572845b001c11642b9800e563a15bc0071de90ad600395ee8507001c77c423d800e3eb2108c0072b79082e003953c840b001c7e741fd800e1b320fcc0070ea507ae00395a483c3001cad441df800e56720e7c0070d21070e00393228383001c3d14119800e04620dfc0070bed009e0038026835b0df455541ab8b461d343d740d9865e4afa049c5730b1e11f2041c045299901e602183e880e303d49f04065809a4d72031c7890f06183c357405d86425682029c00300a63d9c7be82b91e31014e79b82b705763c82020c6412c4d00ce01f817a805b07dc1068e8a8013000c7c0802d0066401c029904300120f7479e805d1fd61834032903308224094413930300c63e94020832480c700b4019900700a6410c004806520660f7479e80031f0201747f5860d08224094413930300e23adc9c08063280e3d8c0d58e1480e30c649ca808320b501960298079208501760299043005a1dbc0038033200e014c8218009005a184c3b2905b07ba3cf40018f810f121e1c2af856520661494280805d149217dc3208fa503f63adc02192fd02823d8a02ed03300a6410c3098033200e107c9848eb68013014c8218033200e00b42af856500121d943b780410a4a40cc032841f0822017475b40659ec6416c1ab835d03c23e9418b82f11875002602990430066401c016800900831d943b7905b0a0240ca004c053208600cc803802d18aa00248298631008220e44008063293a3e92031c55f0aca4e0429787670a4d010619283f71f4a018c9c08f628013001c62a8053208600cc803802d00063e043c487870abe159431d89610ed617dc82b85f90c263fac4148f3d008220d41928fa527024d64004852e808349fc02040538066401c0478eb70842000c7c080530c0244a49a1405d80ca3faa029c003041e3e02019c0031f0200cc029820f2085014e01983dd1e7a014c82d802d00063e041a7878306ba18fc3b5905705ca0aec02e8feb1b2227cc8b1860f209a1c3c30593cd115a199c3e18d8f0d0e070a02ec0071e7a000c7c0905705760d741a782e50f121e1c30989f30bed00ce016805d206600cc3b7904280670174819805320b600b40018f810c0218a40388f3d035a1fbc4448033203e1be432b4033805a0174819803300e23cf40d687ef11121fc4448805320b612bc82980d90922024c77540d98c52000c7c086010f121e0c32b90290dce) (q (ReplayFast.packedGroup 6 0xb453244ed90fe5732084c2a302110d3e34681f7041a4282132c38d1e1d097e1d487fe81af1b6c3c180b5071a035c92f87ff1eb9035e37f80b5071a17c42f581b50032008c0d9801f0f3213b41e083a9074e59d42fa86ad01ae1b949cc834f0266097c1198265231a04fc8af425f8752097c48a47998fb20ed43fd87ed0f3228ca3fdc0b5071a1a8cbec46ff816a0e3440a86db0ff60eb437f47fb816a0e3440a87d8896f158c25b85248fdb0a7414489ba81af006400f819301ad1bfe37f81a08fb31b6c0d347b586e63bfa05ac0b52f7e0a5c14689888b970fec2e54265836a46cc8ee912522de09943d1c915023e26da3ccc28513b11ca634495008bef004400f85f70f321ab405b46db8c6600b22fbc1b7036617d43da87988beb06dc0d98383049202d2276c1610f061fea145c28b13d50d3e0dc81b3070a0b72168c7bb10de189a145c86b051627cc2ba87a324721d7c3dd8397072621bc4968a0b0c4e1f6453d428b950204461a7853d022200b43948385103221ac01681110e520e141a382b3069e06cc13a828b135a1fb419585f4851721ac1a78111005a1ca41c286210776166414587991f322592088c6db0e760d3c4358a8d005a0cbc18c80110046044427682d10bee20e454946db8db60d3c435882b151920e62cc80190046254c3d781330c1920ae016831906da0044011811109da1c84168883920b2416c1c8925e89db00b40dc81b305ca0d1c13a84ed00591b6e1a7886b005a1d343b08a8d09db166400880230db63e6408884ed14b618844ca46db8db62ae414c897a8db70c642fb808d070a20749228a87104a26522fac955129a0b361c282cc89db06e40d993c2869f221c1a7859d10d6004401181b9036600b42fa888911161ecc36d83190ec20444172838506da2a1c14984ed121d1b6e435834f0b3a55242fa8887111200b4394838510560db41dd8011004606cc08882e30e422a1c14986db1071222e1a3802d0b3a5524415872906320db40088023037206cc08896df05c922261a78f33005a004401181b903661ca408882e50ec24d222fac34f1eb20d3c1dc85f5077600b43c285e30bd606e40b084950f31221e01683bb069e221c1c28815033d221e1a789a9052609e4559888313bd0d3e016834f06321ca41c2832b05222532166c1b903660b7c16682dc869f00b42f585f5069e1d6c1978729070a22240168729070a21ac0d987ed10330a444d447ed87320db42bd888a869f00b401180190fda04e443581b5036620641c28887142e2a7c55f89770e82048c1a74887805a2a4c2fbc3990bed206601687ed10d6221c444839906da0efc40d88cb1f6220622fbc36d037206cc2bd8839298e17da445c839280a17da444c9ad051625ea3f6c1b5065e1fb418948878522266a441c59d2ac921fe40d9241119620da435c29711b9219e18d880386de200c3ca486583ee083c8e1484b8b224bc241cd24d077d20560b08814906f3b646769554906b436c8c2813d22b120ae1cb8393123920a62b985b489db573440e87bb248a26541cb8fbd14b613b454648278b1e1eaa411c09f02d120661488986902b1e141dc925e876f0edc400c1b5036e572a3e7c5871df51e663e78a33052a262236dc9890642261a05ac0b507521b6c4a8827b12990d3e8b081f722cd097e4da83a7075226dc1d58019004604cc08f831f078245ba119c25f04ba448205ac0b504661df44a64233816a1e64016834f066208cc3bec1b503662002119c77d0f061e140d9895512ee25ec4b8895906ea15cc151839f1ce63e04119823910225aa21a7c0b5069e0f12400cfa503ee3e023ccc0b5069e3a2205ac1b7037202d41c18798816b26544008381016a20540d9823b1175205600897f0900306dc0dc879990020d92378d1930406469233dd1a90406465a05ac02924be0e041be83670022008c0d9801f016a205408786f10cf623744aa8977129a3d542bd81070fc223241e187988de3008c008810f036a06cc14686f11e2120560088019010d20060088019003e057c05a81168fff06dc0dc837f2fb244341b246ad8d5a0e34bec47fb87560e0c92f4505866214123fac6af04a11fc61bf8011036e06cc00f965d2fb11fb60da8019004606e409a96a302711f3e148829d13491b7e25693ac8a0b06d400c802303720e9c36f85048f8b1eec92284ec8113059c0cf402d93e6008c0088089033a043c00c87c507820f0c04388f5020e25a40da81b7037206ccae38365005a3c623e2c0230022043c47a80110032021c0838969036a06cc194868d03ee44e23e1c4f1291914160da81b91da902264f98505011228943e1819912a62a3447a85e915251f0e512832706d2141429e85990032008c953892d0b921f0c549853b0e9a04cc3e287ae8f8706d40db82852b4257344e58a0b0f9e206a282c02300321fb40cc813501121fc428289eb123627e4c0f92410fd2206c46987c30fea3ee44ff47f593d614ec76d89e88f8727ac48d873b0fea27fc2ce87b3076e1f0a3fac36f036a06e414287412b9a26d44f4831926791bbe3a082f68a0b28942828285250e272a282c7ed03321fd404487f10ff6086440d82850fe20c9c1ba8023003204d40da801103661bbc03f8087212e42ccafe83350ede1d94bbc90db21d20ebc28289d08ffb166c79146efa4820c9c37747fb86ea) (ReplayFast.packedGroup 6 0x247e2a08f7e923b11dc22f8467008607aa48dc15b120923660cd819d11b118961e383cb2bca15e431247a38f4615fc48ac5410ba524161e683cb0af20284a6747a389ca1e8c4828541151e245453e877f0b2a048454a88f70af6243c1ce853b141924562c085c90b3a2a52482c7a3120a048453e49138b02174a482c597074a1504547877f120a243a3d1c541151e1dfc2cc85c90aa615bc1fd981502361e8c1d28597121d1e8e2a08a950b321e8a487c15d079a0f2c2a787eb030d24369c8964c92170dbcae64909853a2a22473d5c111ce1b8cab349058ade174a3d1c3fb09ca174c94387590aa61e8a3dec57d0f7924060ae83cd0796153c3f587e1031203740b748f18af61dfc1e683cb0a9e21043f085012bca29722bbc57b0aee23c247ec6851d810f7e34283de91f7289c14b896a91f3165447a885f0fd60bfa47ac3cd0792048428448f380fe0ca40ac489582e25d7c08a46f1912a1bc2475c2eb032923a611283490556092c92e8047004d23961528eee8917122c9f392bc91c722d493c87b491c30894b6a48df8416093a46ec5770115236e1e583cd107d230627092ac917f01cc91b41cb808a072a45ec58f0b222f8245dc6a524e522d62b8808a915b0eb41c1858301ad229627086b8913738ac7128f351bc5224e1998112911b07a46bb488b80965bd2444c59b09c24fa2443c4db2b2921fe6ba8107165d19ce33896ce87d7185c33981be802300441f540d78022035a0dbc011036d1b6e00886da8a37004428d4245802209122b0c0110ac1176600885d88bdf00442f7421d802208720b2c01102c921d60089162892f004424b43bd80220ef223ec01108f91136008844c887f004421f43f780220fda1fac01107e90f7600883dc87b700441ed432580220c9218ac01106290c36008830c86170044185430380220c0a176c01105d90bae00882ea856f004415b42b580220ad2141c011050508f6008823c841700441054205802208120fec01103f907e600881f883d700440f541e1802207820efc01103bd073e00881ce838300440e04119802204620dfc011037d009e008802690d709040e8406180c24e1241cd3930f4120ae2c1970e903f083c89d48198b021ff240ac11f03b245a2259d5770966487c21690d68b9b04543e7434f8b9a0d3a400c5990a7a3e623ffc58f0f1d1fee2c8878e8fe3232c92085970fe2061a3c7c4db0f1d1fe608d96a48fe354cc7dc47ef876a0eda1f5c38307d51ebea9595610f5d1fb69e9867d1d210c269e592b329890c16184830506c906ce0d980270456070ca5381f08e931d2415683108fb3154c1fd94390f47233445085268f334a9c3fe40558eea01543bd4793871e5faa3bec00f001604e237fcc3115ca31fc63c82d185a2569a24fc24d2926127a02cc05923451b6e1fb8ef28abb0fec9db416d86da206c40e92410f7616ec0a0816c87bb0cbc1ee44b78aba12da1aec78706b90906001824087c716141f143d386d20f4a356c41f10e9082621282088d1b0d443fc4679863e5c4a247d2c7091d18ae37d926a8c53169431545f786fe59ba2fac00f0c510b4e1d382d280e3011403843b3865e0eca145c353051517c634c94248bd7000c74343638bd60d8a2f1c1630cf1157e1c5976c8a0b0e1cb5843dd875e0f72192c5a1064913b6bd89370891f191cbfa43bd862a123a1b0c35b11350b361b4881e856b0cbc15a42c38632429a15cc003058501ee068807a85170d8415c41b982fa16b40d397a32eea611c636857515be181c14a8c00836f0e0c1d680d6836b135c26d8c5881af157c97340b58b425562015c3ad04e9008e112974880333d2c2da4011816a00ac00880d70031007e119913104b6471a00cc37f2fb206dc0d98249059a02cc00f8019032e141200cc67d00520ef40da8019004606740cb81332e6613b40dc8a1b140e284c1d1828a837306d41cd85e30372249c4a3828b1271178e0da8abf14de2abc145c571051506e633e811f073617c42b98591030e1f9492281b90bc627c22f8c1b515620314aed825d2231178e1ba879689db277c4e289b70f46275c48a85770373134c393401f86fe06dc0d98249059a02cc0dc81b3003e0cccc0943bd836e06e43c283ad06c90b3616689df0fe20a2455942cd836e06cc1bf8249013a5f6433e8f3f11ca1fc414488fc802300ac1668010876f1e0cb9c42cd850a0a5c4a8428b89a6097e11992d6805700ac05a8a2504aa06d400d825f111e12f4004840d036a1df44608fa4802300444ae411189ce504a016c081099e435a008c1b50022006403f8087005a07dc854402d8366427a015c0b5036e06cc0888319077a00ac06b886b07165f64124867d01661fbc01688bf0be2178c35783b706320cac190897b12b25bcc2fa890a8057044418c83bb002206dc0d9801f02ce13b41458385247a0b34124802b0d190a2e1dd8327051513b60d985f682230eec0d984ed02ce04442fbc38d1e1e17da088c4ed02ce0eec08881a889db17c42f181b70366035c435838b2fb2092405986af100217c42f180d710d60e2cbec81b70366092405986af076e19f41d783b50d5a13b41b787ee8d5b2504493891d1db615dcadf881c8d1b0a7455944ed836a5734276881d14ea2afc92285772eb117d60db9290805b004400c8023037206cc00f87932eb21c842b9857705be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6521a0c7532eb1017e47b805f07920d042eb8a8f07c214e4522855d109216bc1fd84df2411157629c8a4507c2163c3c085310bde289c0cb892f074a243c08d811f0aba28322f7ca450bde2422371d58b263d1b1e1fd87ab0f521aec39d890c8bdf0f1c1e48f4703c2126c20091e68baf175c54a44918922126a2ebc341003a2a3a2eac38f11023e543d187ce815302a40578026817318443078792803b169c2c3878302be10fc7eb95450e961584397873307d617bc2b684fd003a003c07c80b90f9d174629a8a95005629f21a0c3410ba224bc1a08a95032e289c7ac89088ba316443bf857302ba236c3f283cb079a2104436817d030a16dc0d3860b09b62a54b42928713b50d061a0805f07c314d453e434180be14c429c83410ae60f2c1e6877f0b1e16dc436884102ba24bc0cb88fa8683133426d8a451512134c3358a5d08de16841fd964d06775d5422f83e10629017e37188f700be143440c85730f02217c3ce87810ae629f42c783c7079a0f241e594730b6a21cc41e833b2e1a287c29f83fb1fe10cee2b983cd0b1e16d443c87cb07961e04a39833b01260d047b897fd0bae174476d87431162226437685d10baa0a14363483bb08e069a40cc05f0a1a23dc40c8a8f032e24bc41d98470c0e265c14a8a8890771e04424885e90332a3c02f850d11ee289c40c883a91030134a6895350f2520ee2c7883b09361faa3d1c4390f2515de25d852e836f161c0db44858726006202fc8f70dc6061402f8a950f4622042428a99005628ba242c77f0ae61214515885f0aed121601584852ada28d2242c74d00564f442424881954200ac51d47a38f462a84ab688828f4714343d18881126a23647ac8a9a91b31e8c49a826910de491402d8285133a545c4e948818e9a3da41dd8185034d217e1e683cb02ba1644a39485789f204a4085943480bf2a541c7805f10be215c5308f0d2bce26741498a9a90bf017c42d48579fae215caa2485b94ba29f451385a31159017e23d838f0b0e0614aa28fd700be212454a80bf10ae24d454c85910fd5215e30b85ee8d9f1b3c0d547a38b221e8a424c185150620ee2b88a5c8f4705741e583cd0efe15cc41f886f10511b8e47b86e30f4623ea40cc29d1e8e2a223f5c3c7079a0f2c7f48fe528e51e8e090879d832e24ba371c50d07920f342c685090f8e21c42dc85b50ae615c447b8a5d151e0e3caf384db151118962d388ac836f169c0db450d830a2a0a24dc38f0b0e126c3e7804d1dba0fbc30c8792886f1db43d043df865e239219ec18512761344b42893c830b189451383df067a1e8c1e683c9033a14345538a55033625242ca81210a6e142442d885f107a1fac21b81852836133c26c80c113ca29dc55d859b2ab114360e0833d0f46066c2868935124623644a185370af65a1449e84d90dd610dc49487c5107514362fd873b03820cf43d183cd0a1a2a843ce81211ef60e8494389e08a1b4ba419e850d2d0a1b8c54d828913a514362fd873b0b2a1dfc0ae83cd07920f2c090850d10ae217c41f87eb0af6239a2bbc19712690f7e1ef833d0f4629f4522881911f2066c49744d5878e0f2c0508579090d0cf629e833c890b0a244de433d867a0f7e3128a26867b0674478859909aa0f7c2bb88f70af21bac2bc819b078e0f341e580a1090e212442287e11dfe0cf424289430b2e2b02242c19b038212121efc4d511e223dc1ef857903360f1c1e683cb0142121c42488450fc23bfc3da833d005623b4440867d0b2e3f6c4a148ed879615e41e380a1090e21243f087b5005623d4440c9211581135626688f10b321e8c26a88810af2133c52696850b92066c2bf84cf1246294452a95470b2e0e941bd89009103133c47644858afe3f6c2e4867d090a1e04440891b09d223fa440c59709d224f2242c3c70796241c55d85792a36121444089ae91eb1e040ad89050b2e24ba2bbc7a30aee133cb428a4c8aef070423d85772d0a2ad447f86eb878e0f2c37548f19efe29722bbc577120615e4538479d954214dc52846258c4a297449b890911ea14f40cc879d151e3d6453e8a9511ee164c0ad88f08f3b1e8c3ce48f5926e14f449b89090a620eec0cf9605052223d23cec46f09de15f435097052f7a1e740249360927315fc3fe4937921224dc2cf86251f32297249bc90907761e62452c46f0afa05842cd8ef301aa3e7445286e13022147c499c0090ad924ae7ce8911a822229240cc53714f918963d18a45053a2a244958625103223da47ac99d11ea2442312c4cf0c4910de1e383c9010210da498c3e907ce002cc00492b926224bc49986250f460f1c1e481990b8e23b48f89209010224aa499c7a3099e2912498c53d0a6223d453e492ba86e435a47ac59511ea4b8cc0f492587321d7a1efc3c707960f7a490c63314011e8e27287a2922f15fc2e44883853a2ad23d1c54111061e8c547892f0afe167c2e448838a821dfc492892b02b615ec4418291122e19ac4908a5d01425bbc79f49218cd624941cc87a3079a0f2c7cc858b0b3e20fc48888cf2a7e56c248bc9091249220e4958931152a220c4908a5c910724943d18933127a220c142891692670ee4ae28a8892631e8c2be8a691292167c7cc8925053a2aea496c2a514cd24ae3d188f7033224ba492c925144d249e3dd95e0924b066c3d1892e92430f1c1e584d507bd) (ReplayFast.packedGroup 6 0xbaca0f47eb8a725f8a17ac235053e37fc17a829d1cc90f2e23b963685eb37fc148828519d2586c6a8429f9c9a0bd494382f5079608d414f81971132206432f822506fe0eac0b087eb169e2c4c2c7837501aa3bcc74883fd0cfa3ea41b247eba4ca21bc3f5481990b6336a14fc2f5053e08d23f6d3972bc2334214fca312522575cb0d8ef30db20d2c03a97412cde07cc9c0829f0e090bd611a87ed032e5a1417a82891a850bd62d586090e7658641d58d4f1ba226e440c8d970fae0a8c18f880b05ea31d23f6c3cb0fda08d2473cd530512399a3f6c87d0fda065c47348f789b6134c71e48f586ea20b2473c8990ae6239c5a78d9b0fee1faa473c58f0b6e21bc3dd8819004a23d240ccd972b4e2d2a3f6c6eb10fa065c3f6858f11ce133426984d711ee23e469c88191a5923e61d188f90cd61c34385867d0d76498c76048f98502315247bcb3710322cc2473c58f0ae616dc43787bb11ce23d658295a71a01239e2b9858f0b6e21bc3dd83a325ae1aec47395e111e30a0457048e78f76239cad38d8a91cf589459b47ed8fda354a42dc85b0b1e2d3c9c38e66910709ec6a147eb8ae616dc2c78e5287970f2c94383cb2d0a220a1e5c8e7046a0f2c3f5819716991fae3f58e690b1e15d432f8d992b26569a3f5c4d32bae38fa1e5ce69046a35441d1858f032e2d3443e8d9911c6569c71f87d707961faa43ec3ab137108d611a81a68d070c8475c437980be0de41d285730b6e4b5c436886f119649147dc982d0f2e1c3c31786030d0621f2476c2911a41217e1528fb4846b08d442f8e632d0a5dba46cc0b324e5217e11a885f11b24a1c733829b18f1239e73288e5853631da46cc85f0342220c44e838111b1236e6a7829b182923662b997411162136c34082171a2122c66a788ad850231d244ecb8f05122f92441cd510512399242fc2352d0a394a41ecc3b05fa0e7408f84a490331a9497747ed850231e211ace4d046a068441e8819044a0ea442f87ed2a9a21b444e47ed844a163c5f2889d09b621bc92287ed06ea197c5cf47eda73a1fb45e8485f844a2f9c732954d09b621b472885b8903320642b9885f113a21b49208881113a0e9c1988882913b15cc2c785b71133136c72748838b1e21b4437924129f64914a388359054a353c68084db06ea1fb49ce8d3890bf2e3c0528be4907b163c11a81a1070220f411283a90046217c2b988832a9a21b446e85b7099a135c36c948d1c19220e2b983a9044a2f4446e84d310de4914ba08bb111721aec32f94b9173e19841ba95230e09217e01183a9044a2f9c71f954d10da22d241ec235034220f442f85730b1e212444092410fd221b446988dd0b6e555426684d70d761c2438586a50cd63832440d4712c1e344242fcb8f05022d92424c3812e8120f65f38d5128e2490443688b52c0a38fa11ac235068733941468c72846b163c11a885f107a15cc42483430b1e216a1a1c58f19ce136c2db886d2482583c1a18cb090bf33a414a8e649093163c40c883d1092216e3c78e4e90933244b108ce6907b2dec3c78be490332f9c6a896211cc91fae674827b1aa108d60d083810dd65d0432f81370f021fac0ae83a510320a3461d8c7718525dd4b07837905461f943f48345248a08d43cb4819996233a4601811f0ae601fcaed8727212e1aec266948d011d1fae5bd828d16c91bae3758c91051a3052375c27b0502300a346c039303a0b4a2e8c20b11d1162e2c38812861b169c186454faa3e0c32286c00f09f90c363d987450619135635d928c827303ec09c43fd81f6223c346813980ea04e21f0c6a30b52058492d85832e0a11bc27197bd25f218740588315077a0fb41fe93ea879b4a84bf443cb91961eac35d9624879319ac91b43c784160ef4333870286870cc4b79433d8816005c27e41a382fa06820c2c7e5119e3ee4b33873b023600e202fc8fb07c20614547805f067a0f1a02fc3430a1a017c2ba83cd07960614547877f02b651cc2c681a3005624d21e3c343030a2a3c7ac850d00be15d41e683cb0efe056ca39858d078e0f2453e8a5d1512537426d89cd113a16e44fa886f10e61eec922883d249e492cb8681030e422914771865b07f6137c4b5955b141a07648db433d80be14342ba84d30dd506161a183e1067a0d0c1f0805f0a1a15d40ad8185079a0f241e594730fd640c4802843b0056150a19ec3bb0a1a017c2c6833d0b7221bc42184d510b50cf62c588ad0346153c19e89288a9f162c456850d09a614347ac84db14d50d0e2a78a9483470d0c0be854f00be059c0c281a300562a521f0c54f0ba214321a1c50d07c2017c286857510be0d0c7a98a7c8dc714c4371454f8a1a017c2ba83cd07961e040ad858f28e6153c3f0906d103221241d2839f125e0f844fa8a0d025e1d5401c48498a1a017c2ba83cd07961e040ad858f28e614e452283cd0796143402f858f0aea1e040ad947307c2017c286857502b60f341e595a310de1e042c794730b6e133429888cf0d8d2066513850d0b1e017c2ba83cd0796568c3c0815b28e6153c3f0881d06da0e641df814d2471153e02f850d0aea056c1e683cb0f02163c2a747a38ea21d1c0df479d865a5ad23c9d6b907ed1d4e35487a48bdf0fec23784df2c95175e46586c680bf061402f8a828b5f16940af84df08de196c2b683e309f20bb22aec5a503d6)) (q (ReplayFast.packedGroup 6 0x2c08a40d781ea0674016976f01ae226446d40d7805a03d42c3955d1fae185c0ce976f09d61f3c0af83830f06236c45680b304860ea441c86b301ae0f845f480c1013a00b407a9761088a21b443992410fa203b43a2886081af0ea406b474b875a0c323a2d2f100fe30ea36ac13f230903de0af8225112a03dc1db44eb915a05c401685871fae13ac46d4551907a2d92275c2250abd111647885b682df05bc47b8e6081af0e0c2d380d687c3065c07a43cdad22517207ac3e1033e03d42cd802d0afe0f3427485c92a36217451880d50db2131438584451fa50f8601680f5079a078433084e907b31b443854139827209b2141c3c90e0506961c686a311c23ce207ac0f51bf60f340d381a52c360a4467241a5850a353207ec6d52b8a4d243a58551068e1d1414181df2ee503d61ec81a501fa0f3407a95d710b90f6601683cd1e8e03d207ec3cd005a03d46f8860707b203f40d243d98c0e1a842c18f0107c2027414284eb07b22e3a07ed25b04ca0e34350925d008e23fca5740f5835224046f8887b079a00b40f086d10cc2069c07a84cd0e1503d642e83992be6163c47885b710f21f2c481886f1086551433e8fd70b0e057c3c185a91de603d4b1c80fc920708646c048f18ae238c207acef301aa0784af9809d0f9e03d408a96c90ef921ee0d489011be200b4478887a920300b41e68f07035123ee397831491e302fc0d34863815a009a003c22b10c6001a36dc5750ae22cda05cc38d076a057c112889d0f06033406a8ef30db60c14056827709361f3c1ed804b01721ccc354862291db01fc473c32902ad23963548697037d226630388f690bb23b442e43cd91320f32275c4eb16512376733829519d5236e46d8c03052a31d246dc29b051a339a462c8c51a9e0a5464848c5851209ec67348ad91b60a2445648b18c06214a42ecc91050a32f2361d5e124f2237231ec5df282d01563ba80550c7a1dea360c6c30d82214e42993a68f9b15cc2db885d2a85124e2ed8739092512fe25f80a301422bd225fccd1013e2cda19cc5910f9a182a0b7c4db1c7500b611a802d02de239473288c5097e35420b7c02d02de37fc14b8c7682df00b471f823512062f9c4588e6911ce06745a680a10af205bc674828d18ed05be1d48225247e17dcaa681d706321f5c0b7906d067236646e788ef1ba5239e6a888c5850231da458d287075a00b46a882892b8a39923ccc08f213100b6173802d0f3121ee1488cea8f330a44462402d85ce21ec01687990776067caeb88989153180c39588a90fd922763c392c08f33008c44c402d85ce227411a889907760a5c274879918aa023c0168c60913b21ec112929105ce226614e829718e921ee44c82e690c301fc5b248539122017a286c50d07d9017e02f88528fdb017c43047af80be21ea280c22707ed13ae1428b04897f13bc28042e7846a23ec6f882e7097e13ac3d784ef89de1b647bf8889088a1c2a3d7c4bf046a13ac28082e68bf7503c09a450189de166c48344eb85ce08d425f891f09de066c2cd846f120217ec35b87af1df912fe11a82e711e213ac0cd92870a022f6425f8e5289d708d447882e7033613ac2cd84e108de3dfc2a085fb0d6e027477e8f550fae490444e87ed06621ebc3f683a725051ade7a29535253917ee2cd800b001a24aa275c4eb0bf64ba42ce83ad033615f42708f7f061a1d9c7c586b70f5f5a2cc0789108d6f0eb494146938cfa00a4307837f0bee0894997801b0d261904a5081bf0f0e081a173c2e7046a23c43d788830176166c27486d90f861c2c384808f0cce1b3435b88bf2469220e1d48225102a13a436c88818e161984a5c47af9c6257843eb924103365a145ec87ed102a220c3d7482f8a825a3240ac37f2e811fb64408dd51aa60e747a047af992251c467542e791e208d4173819b121a1fb494387ae8fdb017c1bd815b0efe5bc41d287ed0fae1f843e4924111962324b078fb92aaa492c760862f0cde180c3878743115e20bc0d781b106890b9e4788235121e0b9c40a819b12192056a3896210fca249c71e42e791e20b9c11a47af9cce5b8472042e791ce166c487819b121a17ecaa482e70f5e22c46de881518c122c6b7088b0921f353cb708d38921b2f94b708bd09213041c6c549078db2556438588bf111124067bf854109de15f43528f450e1a5174058866707d923c611a890111e213bc0cd859b2d0a3dfc5a789070db255643858889088a22fa483cacd0b2e0e94237859b09de15f458294710fd2234c3d586bb2b02222477e800d253a3e2ca714905801212ea478c23512022cdc27488f1160a1b643e18b31011e00b2481c19b046924065a5829b15c113c62788ec68e631cc439b831491ff0ed40b086a5070a089498994a529163ea405881fd24a2198a275c57d09d6150453448fb846a06746f847998a821e62463c0e921dd0f366fe829b188d0a7e2e391f6846b393411a829f079a0a44463889891f30aac17548c7ac36231614b8c0291330a1414b8c14879b226414f8291053e0bd411a88c501aa0ed42b988c7053a339c73382250799231ea8b829d19cd231614e82851a9d0a7e14f8df08c6b1a2c05188c5118e211442386350911216e1cd82f6854f08941c583b502c24c4ca45961503fa09cc331810b24a20a9c2b2909c903356341c382a5065e54dc43185f5089a) (q (ReplayFast.packedGroup 6 0x21c0d3818d079500ce2d68087034e215c096818f031a05d4162838b079605ec2aa877700660894b0a403390ae06340ba838b02f615543bb81c50aa654e40c7812f0b4a125415780f306361cc41a0803309d90c6e372804f063512560e2838b02f6155ca9c815f080a58541ac82e50e6e12523bbc12d03d6070c04d43cb821a0f2a0bac0a702e90b162c397ff0d2e1aa43d1953911ca1cd43c1815f0f9e043422681c301360b149c8863f0eed0f2e096812907951e9e90c91570282460a3a5c4d709a6384a360c55309f23c72111c51504461b92043c0871bf20a5c63841198b5a13cc70881188cef199433481be806716941fd84e70fb200ccaf54477983a320c1438c4e87ab10143a8852a878f14e470e4307811e435a166c69f07ea14a427b820b0e7219843b84277876a23aa131d1d922de0514859423386420c9c6b542238562574a07bd2192306051486b40878b5a069c2d2815f010e161405994d50c0e11bcb0282231de608cc13184f901ee15b400485ef07f659cc37242638a6211bc08a92bd007e012c42784a3099a137c33e86ab0d3216e4004886f0ada144c3d1924509ee1ce40df82630ede19041a79775188a5d6414e8c8084c71dcc18c83d524da16b444d828910a108ce23785a5046613e42b685ff001108ce2d2823308de4af442784a309621aac34c87a30a5508ce237865b001215b427b84f9257a128c3558699037e1014b2886430a55088e23785a50252063408a92bd0cb600fc42784a30012133425686ab0a2215b4b28822309ee1aec1ed926d25ae15cc70d4119a1ae5e1489640f78cee17c206ec12d031a07ac045c1c32855021e2c787810b5a069c04385490ae25f4c6bf839906d20c9c10c89a110361aec045811b025e063c0c68dbb05460b3440881d7043e098c13b8d3681173bcc1428d36810f16b40d38231010e0464097818f031a0374045874b1a3e21b443888cb0faa08bc6fa858f07461eac35d812f02360f64c1d80f702060abc9428232855f16941c584cb2caa11dc0bd8175815a07aa07bc1530102378206ec129025e163c2d2838b02be0894b0d80f7015a0cd40ba873b251a037435d874b25aa1e9a0bac1750a320fec20287750ef2184433640dd844a4a3418386bb1e2a3bac06e97e882eb05d41b282b129d2177c2f397550ee614fc33641758aca3e9c0044119810e163c2d681a70b4a08c477981191f06519c04583910e96347c2bb886d250a232c11987aa823316b40d38ef3010e0464157874b1a3e21b443888cb0faa08bc6fa85ad034e3bcc68f83a30b1e1ea439d87ab0d7602b406881930b4a0e2c1ec983b0d8205d4430840503e20f1a430c0ad001e3bcc2d2838b0a5e154c0bd8103112a0d64533831902b202046204175801202b40af8861080a12c419a808f0d8a05d402584bb049a218e27b820a90c302b41c5852f0aa6158c27b817b2c96012c126820b0e0207b43274629985e0cac43042af846216b40d38ef3010e022c1cc81190326163c2d282af0c520fec70885b7050a0a7443c87cb10c518a63aa85ad276e14bc298853f0ac62262157c755015a3bcc1c582af080a3aa41e3c31706b20ab446f42af8eaa02b4007858f0b4a0e2c9db852f0a62154c2da817b10f222543e5835914ce0c6443041198b5a069c779858f0b4a057c11882ed09f204643a58d1f10da0e8c46587ab0f5208bc35d873b0c5214bc29f8405097212c4004856d02ea040415783c71be91b0626b8d1a823313e40af886701160fec25c82ab001215b40ba810081ef04a41c581eb022a029c0bd85550135021e2d681a70b4a057c3c1858709363c1c0438129025a063c0c688db015a23dc3e7804b049a1aa434b80f70d9a12b427989010a7e5dc2043cf070b5a069c2d2811928ce0d441c8857707f6021c279808f015a1b322bbc58f0aee1d2c43688cb0f561b043d44087880e0fec46d808709e613e43668171020115de433978f113e4d9208ccf070b5a069c77985870b4a0e2c0af811909ee13e417680ad0f9e225402583590452093435487a3037e1014456852b07320e8c1cf843714ce342a08cc7830ada15dc23a811892031b940df97552e7e131207bc38b01ed23fe43d81be915b1d4420293ef115923de05688e1807e1f3a46dc115004e029c3e748ad8b5a1d44202852b0a6214fc44cd7fd09e653fa18dc22904a1022e18d829d011521ee27b871e90cf605429785310e76235a431c39904323412430c399052e0efc1b4836f185d21761b4972c907b029c43146c18e761aecac14657aa720d043a886d1079d0d0610583bd0cce6012077c62f2bea5d6414e870f01dd0c6e1428cfe82331d4408c408b86d20e642c79793011629646dd8d371c6e0c6c433834113421c9439186c081170e6432b808a8e9722d46f243d98a7e0f623a2c571179d15462b88e3887c31b5c96843d989ce1b1a1e5c1eb03860f2a0b7c02d02de03d42d680d703423ce4397951f2be21a8c1c183ab078a5b543b5822918f61b440df416f82de0d0e2d6834282df03d40169761005a0f6478680d72dba16b40b786db1c9e394c0128d4287b300b4a8f874b01e90d0e06b81a084df081c44e81fd04dd035e01680d703c219841a184cd07b10d0e06b802d01ea5d842c38813308e06741f0834311e21544359c28d19b513ae7eb81e10ed61b4c3854445802e) (ReplayFast.packedGroup 6 0x43425a84b10c9e218c2974131902a582c004831906fe5ca407b813112320f040bb4131826241dc85490e902ae096cc0141318102314a07bc13120ee039487740ad835a16e4436808f01ee436c05681d5010212c42558c5d2b0a2d7a0ead0db01be44ba07bc08f03aa5a5c07b41ffaf2a0a0469441d5a25606b629c9831050234aa0bbc5a102be05dc11f81d50e3a1c14254856c8263037c06d9068815b436c10091c080ab119c23080c707dd013e01980ad066654e432f802b0b4226e40cb835106a60e44ae8804f01661614a6a93d302061a6408c855f0f4610143b9877508a2190433b85330a62023c4279651099a03042dc886d248201542a2857303122f7a02ac5b910e21f5418d85cb00fe05640ff90a8809f02b4019833313720d44ae8835311de065c32f837f0b5a59c4027853f09e6384443091d702e206b417082470ed2023caff92210966487c16186f518b1013e0568033066626e41a895d106a60dfcb38979311de065ca9c865f005616b4027817702e206b4170824700aa133427981310f46544c35d847080ab09dc16e875d08be023c46d404f815a5e4c019833313720d44ae8839106a623bc0cb865f00560dfc2d6824f049210e402786af05b611d402a8c492c9a0304266831b0b960a0414d8b928b972db45ac802516d111c63ec8d0f08e2047c5c6413187f600cc0cb80ad2f26197c015832526964bb427c978f023620f435d813108e31f6423895db171909de19285cb001209da192d33300de101c29542778b420c9425b847704ee130a28ec7a30ef1122ec18835685bb148c28e82dc887300cc056865f0666065c1bf817b0aa60b74b4b935328b2173caf642dd8b5a17fc2798e11011e03da06ecc1906722da2056c03306fe02b405994d501ba08942fb82c9849222b430f40dd815a53542c280b30066065c0af802b06fe168423784450872196c00482c90ada122c27b86c12afa012c34c811927761014ba084cb2526594c06e82dc88735dfc0068114815b00cc3d485f7015a16b429f808f0ede13cc708921f21ae5c9410d94e5021b12cc62940ad80660dfcba081970bee0ea4112815f11361d443a3876529720f6c45680ad021a525c9d9410d80660dfc46d83fb08ca043421c824a91b716b42798e1106ae487c86b821b306122b6127861b04912186b9280872c7e44b23d4c7a9006600ac16e828110c1227e97c96e891371c742d0934b0fde00241b2489983ca04c49dc471d8aca1c741b248958ad25934004486789ee1c74ae981be90c3351c45e8d491a6e23d467f431d8f460c74ae94851815a003436647ef8e3a1494294840725291f6645e85b710da49043058be1004a2f723d4c19700650b06151810705811e9e21a8429216d1dde22292928ea71344012474b8e6a5adc778472788be010c23346ab8e161c24330820a8d5311dc18144ed87ce18742764657850a0a5c60c462387320e4c5dc45af968a4a2458145778aea2c9a2aad4d90499149e11287ee8947179c2ed87510e721dc2250c46f09c6130224fc04726510cee29f833a893b1a8ca8f8f390e5e0ef418a86610e090cee27185a107f619ac19d85ee892b02c424f447d9db2578caaa4479825a022a1abc5ad06ad022e176808a88ef058cb5544719b9a1c9c5f04409871a1ccc3a943e59a92351c69b96e1160500ce01997aa83930f940e486228117022c0558026880716142d743cb849e093402581c286af13cc70892188637164478242dd98262d8c637868118d900ce2d6803312a6069a164c585016611bc04d4277880e20f2108c5870ea215820e2c8f728b1063e197892c82eb154ca5541198d561a640df408b8116009a086d6f52926119206ec919069e1dbc3b2852a810f038c06d910e806716b40d385a5006602cc04388572b1a0374a6a8585071654e4086819506a605d4a15844d0232100c20483ed1dda1a6423884a2823300cca6a8087016604342d681a70b4a215cac680dd032a0d4ca15844d071605d41ab95390b0a057c237865b2ca215b41f695d90422023c03d410d810e00ccac685ad034e215c176409b893a3c7c25040338b5a069c04388570b4a0e2c019809b02ee05c405380ad04ee009c176830b06a20e4420385a50b5a0434bc98577023213343a5853f197d046620381190a56063c459865708ee0a5c1408d26831f0b943b082dc823314fca7281190cae13ca08cd12d011e5c9a086d5390e6a5ffc354869711ca091c3d1840905c610dc295409b806616b40d3808710ae0e2c086809b0a7e04640c782ed038a01460478050831f0e2c7ca84ec823314fc2d2819502ea0f9c08c409b871604340bd85530b5a069c043803310ae1694293852901360bb41fd84b1038a063c1ac825107ea38443d3409b8b4a0e2c0bd85530a52149c2aa819506a20d4c04d818f080e11f20c7c38b038a58cc3b082e4821b16b40d3808710ae0434176818f0a7e4b6c01980870233195c0478118831f16b40d3808710ae0434176818e855f1dc416b8778838f000c164418f8b5a069c2d28033010e215c08682772be60e2c0ca835302ea0fbc0c7847d0cae101c293978f009e093a0c7c09b2b1611e43d1417586a6071c1244033806614642d681a702ea063404388570b4a0e2c29f818f02f615543bb81c5055e130c27987310dfa5442162d57b04123e4c8f0418f8b5a)))) (q (q (ReplayFast.packedGroup 6 0x335a28ac5391c15127e09f825285930e2c16443098c3621aa109c213061105b62ba816c887311d424f43018a2a10e216cc3012c010b061b982c0838f0b640e3454f8b4e153a173c78b05cd1ad61cf86b48c470e5c31141a5abe206920b7c01f02dd1b7e21e94368d7f1874b9e436386060d8a35ac1230ddd198e1da86628bb307842ec4165870a05922cac5951eb51a662389694871b0e3435187a4872b0e541c98d0c88bf14fc1fd866b08be1c9c1f786190e191a5e2b9836f003119061b7836d1679187e1ca83991a8117e61938369003117c62c888cf0fca21bc7dc95552cce3b642da873b0d76046c06086e28ba314fc1fd866b2bd6174422f83d50c325c722e8c5a507f614fc33584c3123a380a2e7c5711c69162634297588ac321e43e58edb16b9157e3e695430d16152ca81452f8522321a292c321011913b66d780251b6512ce76d8dc88957007cbc644a9803e127c00f84748947392402d8e4a893f127c69282951915127e144827b1981122ea9c8737037d11d614e828505223252238c03d11c110e699c851a87d34d1c00c41e5844a079212fc02904be60fa0dad55b03690f968e081f7234d0c0675493ed060214aa1eac04307dd06d67c1963d03690ef635f8ebc86b71d5cb9543418ea2193a10dc21b041a46aa164d4d501660b2218ec1ef2a56190438242e18dea4882166c6710c761bec37242c39f520dfca1683c4855b0e9c44e4201ae5203ac0719076810f021c4638200844714ac29293530d8107960f2822301e20d9210ec88f03ca0872098c22506fe04c212fc67d2091088e15681e70ba108460f2888e83ff0d6408081c283932f5cc268dc4836b3e0cb03855c82ef302c19c8b5a809f448c06f90ae8067065c3bb87ce803f00cc1bf85ad009e007c11296bc826349cc24f824a81e71904336401f806616b400f837f009e03cc3b7966c81e7007c29f80330b5a0dfc027966d011e0ccc40a960b0226024462981050102421a048c07f2cb1007e019837f036a013c2d681a1003e1274019837f02625d04b00804f06663c3401585ad0756024426684f307f64bb49c8818d18921aecbe280f305360a041618d3d1ab6238c58340f398e205dc12f409182c202442b080f3031a05d2098c74707d103ce2d08195281204a411140918b420f54202818d26ca03ca00fc03306fe06d400f810d012102b6b7c824e812302b43b285a100660dfcba083330ed6007c3308667077a21ec3f784f70a5206341ad83592eaa1e1cb00804f0b5a024427185890959024604786cd2dee092c352813103fe0242056c033011e007c02785ad03421684199837f2e8216b40b083ab0392138c2c480ad031a0b34b8e40ad8756058419984a30b420dfcba09601032a04c4056870507ea082c3c386de815b0dfcba09601075605842d083330dfa12a47d4856d015a1c720e4c4a30b421c2c38686a50d3e0fd4105858910ce12dc3c3856c803f00cc1bf801f036b16b4027966c80f70fcc3bd401f809e16b40d081b500660dfcba0960100f6137c1fd840d075605842d08333009e00ac27f85ad0226162400f84ab031a4bb4ba58765063a17e408982e105360d0200fc0330666013c2d0837f2e8258040da807b07f65d5426f83ab02c200ac0ca81290562574c33b84a30dca007c1f2407b80660eac2d684f3011e01ec10885a1096a12c40c685f12eaa0f5496c852b023206fc04587610eca0722108c5a1032a04a404580b101ed0806043912c836b00cc02785ad036a06841fd833306fe5d041d58438836b00cc1bf97412c0206d40479219237a435c1009830836b136c26b8211036910e62388765087111c622f8467008658421f4c7510ec20fa21f9c45f07e6119a21cc6690cca4d2c2b3886687e7010ca7043e991ca1e7a0bfc5cf216605fc8ec43419cb638d472e86c316890b86082915d07e6453a16ed75b2db90b6e112837f2a4e49ca161cd671172368a13bd24b0f222cfc3428b5484bf22e460642478bb651a211fc5670e3908461408d3083db06340d04131b06204c20f5c3a9044a0dfc93988ad03c61aba0e2c1eb0a5501660b192a8809f013c7868fd70b0e126caa282110e5e158434b80590a7e19dc2008465038a14aa02cc033009e161c7eb95451e1a3c1c0cb802b06fe16b42798e1103da14c43b687690bee0f141a98391011e157c0b8824700b25e8c2e586b5094907b6019804f06fe5d047eb872f0422551478695f31e0e065c0af81ed044a0ea41db871d0562168407d852883db023c70885ad09e6580442895250122122a0bbc3a304bd02b648c823f01ed013e019804f102a581408680ad0cbe54e427683410ea21984368840503aa193a086c5a10a7e19ac27383fb0e161c34baa86d1041502b602796050b4200cc40a819700560dfc056966f078a0d441a98177011e0754a6186670cc20ef43a384f70e3e5b543b482cd0e025a5c0ff810c83ab4a14aad952b03da5584b044177ac0a5e4cc149795306216cc436924116c605dc9788c0c82ef16443f1860a8263314c0409073214a096c609410d90a21b3404896f72a4a1c32056c0330b42013c40a819702be0dfc00480ad044a0ea436c83650e3a4cbc00d80d3271a4ef494a852e815b00cc02788152c16023cb0285a1032e00ac0ff81ad0b7221c405687d50ece1dbc098800d2d2e5c741f495251232) (q (ReplayFast.packedGroup 6 0x1c461468c668d832ddc31ac28d16c117ce8368d7e8abf1e7c578452381aa1f8a12ec5230a321dc2077c0ef12a61c42077c4d304ba0a4412e80ef003e0a5c14e8c068a970a746e440ef84ba0a44077801f19c503be07788db04ba007c45a88790f9617f414895f3193d03be12e829101de06b4388801f04ba5d6c67b8cb71db6208442385d1199a16e2077c25d0522097445a88790f9621c43ea886f248a15c48d097e9035a1c4400f975b04aa13fc77985d1023603bc1908edb0fd6332a077c0ef1969097626987110be60974470828d052a1c440cb8c4a84bb17cc12e801f0d82163caca828d15bd09762a585f30b5a06a400f8ce3003e02ec57988b510de1eec00f85710b5a02844718eff221e0cdc2798c9f1eda14fc39d825c8a971c442a586350146157c0cb8df68c6b152c00f8cbb032e1c422a5c5f30ae218d4051855f11be56547e3854b0b1e1f743948e7091bf0a545a94635803e17cc31a8df715da1b0c6614635803e1c440be863519c2007c3618af290cf1b0c3428af68be7134c3888571035a236c0cb886703c25514369867d11be23dc43785b70b1e17ca47bc5711086028c244846b11d7169406a84050995237e00f8cba90cf065c47088df032e163c3e6886691c3007c0cb8cba91bf3824051855e91b7007c0d680bb11b616b40d488af8cbe044c45748db803e338c00f85ad0352233e32f8af311c6327a463d75b035922be051828d020a43ea44dc34914cd210630c861d309d0a2ebb0828a8bb34d4c0ba428b87520684aa28fd703ba1ccc39785d9051619c4a5c4837a5865d02388c7110b5a1d0e01581a68e231c4441b801f0e860a5400f8743003e226a3a1cb7f051a2da2388c4d3106e1c443a1828d052a320a3a1c01f19ea0a6c6044711906e15c42c885b710da490476c88cb2aaa3ee431786bb0182599c08e85ad0f024bc40ae84ff189211ac42084f58e221d0c27a88ae91370a6c5ab4837906e007c435cb79051a2d8a41bc5710b223a04a2d81ad0b5a20dc0d34867851a313241bc59110da4904978801f070259bcba088670b0e078421b8751106e32dc1468c3e906f232c9209667106e046caee486789a6232c92085910fe22182431cb6b0f9a2d5a430cddd0f9a32da428cb730f9a2eda3fcc00303c917ce1f08df882db0db43fc816d2b9a1f5c0a385f2908b0c8419585618ac22eda3fcd23906da05b40a695cc8fe320dc9de85628fc71b6451647b9a0da3f1c65441b58a7e06d2344c3a30f021ee20d6c1ad0d1234da3ecc8d30d8d1e7e8368c9c8d1306b413d85d68ba3139c2e845d7803e333a255c5d70fad06d63aa81b4892733f48368b00835b134c0d641b5866209aa0d6c1ad036a124c25580a30abe0a546ac455f8ae2157a255c493003e323a249c1b5035a15c42558493067209ec31ac02b003e33d467b8b832dc2065c57d4493803e15c42c780250b6e21bc92283390f4609ec67986c3032e2bda0dac01f035a15c425581b50056124c6ae879f0c6a3262249c4ab035a007c0da88b510de49142499543051a306a249c8b510da163c1ec849324824bc41d286891911124e0cb8b6e87b32b9c3618c96836b007c255802b036a07c613d8ce2836b15c40d684ab036a0ce400f858f074622d4436886f11961eec1ec81f1032e09ecbdb41f1892609ec0f84493af363bfa0f8c53915dd06d6255802b003e06b42dc886f0f761fc40da81970fc506d62dc886f0f7621b4465858f07460f640cb827b03e20eac00f8493066606d404787d90d8633823eccaef15d62b54040963089271f64af08af283e30eac198812f031e3e0c3a493b901a2124c0f847f1803e15c419c87ef84f62de2344c3310d111f8e13d98188fb32be44718ca68f53028c56247a597e6550c5c147a397de550c5bf479f9aba550c64c477b87f6158a38ec59102fa15c4978871d11ea33e23bbc8fd11ea2bf23a9c8f51b911bbec268d168d131fc475485628ce7191cad644a597ee550c61743578d0a1a245c043418d0a1a2465a41d5afa22dba0d6c1d50ce606b212ec73506661dd20eac4d309560d5c12e81e10da2198420283412ec2075212ec4a509561bbc00f85b910de1eec1c180bb04ba007c36597410eee075463881d92205097633984ab094a15c4047801f01760e8cbfe83832e82075412e910301ca42a2252c4ab0dde0d5c00f85b910de1eec2b88753032e07845c68d4b0ea216e443688cb074a129418d95550236030435d83ce8ea7323c146957f15ad0d5e33986ef0ae20d5c1f583c70ea61d1e29c8d2a87d714e470c43578ce6384433986ef0b5a007c2798357203a0fac2b880bb0e8e443c95280250d950fae2d087830b0e55147eb81dd0e5e0fac2ec851327f11d1e05d8747221d1dde5918fc7196d19ce339845f89ce117a339c53f07f61684baa84ab0dde0e0c3c1877b003e1e7c3bb815f0ce51e7e2b884d30fb2352a3bdc4ab0dde065c00f86c10eef134c2c785710b6e21b443788cb0f761ddc0128c8f2afe16ba3bbcb452b2a337a360c57109a61b2c5a48ce32afe56543ee854b108a12243448e5c8ce757cc2c395451fae07742ec83eb0ce615b400693310d811d764368563919649042d095852cce158c7dc47578b1e16dc43692410b425614c2e96670ac7158c3fc47478142028c573471d9726613468a46ef805612aa371c36b06de) (ReplayFast.packedGroup 6 0x51842d78d1f01720f7c03884d50b5e347c45a886f248a055c6258c212e3631320abc08709aa03d429a9461116a21c43ea807f1de6046c0ab8329053635ca2d7c571014a37d226ac08701ea22d443688cb1f62518426a961b1a160a0461944d5a8c20e2c0af83b103ca07f611280a7113a1a7c10581fd2c5107960f28d1e87fb016408a41e585023112053c22507620e2c0af925d04963ea405381e506ca09b406788e887bf01c4bd5410f8e6a0f7a038c071021e065c2b88087021e035c29a858d09a616cc437924507fa0e042d895f3021e021c06b838107fa134c2b885350b1a16cc43887d50d0a16bc26a468589a615c429a858d0b6621bc92297610b6314d42c685710f4a6134ba0886087fb043c2b8808707f916be0cb85ae87fb035c2c685350b6a21c43ea8815032e16c44dc865f07220ff47a983d9177116c640a858d0a6a16d443887d509aa16be03f83d9177235ac09088e689ab2db4c268c3e87fb30740d68b6c87b3048c27a410f810e043c05d83d906ce134c46e858d2b2a338a1ecc6cb09a616b488781a1075626e42d683d915f60a3437f43d989a615c43dc87bb10de189c2dc853909ce388a1b3cb55052a2bea087c57102de14d4269858d0b6621c43ea886f0f760dfc04385ad28b60eac40a89b92cda1bfc18c807f02ae048c59187b51ad501c60388197010e035c45a886d11963ec40878571061e5d845d742f98e8221620ecc1d905f1043e0cb810e865b032c1fb4311852a2e02087c571010e035c187858f0a6a16d443688cb1f62134c087885107020cc4b378863051a0a045b7410f832e021c06b85710b1e14d42da886d11963ec41878815175d01c608784d30dc615c42c785350b6a21b44658fb100e202ec188976115d60a3456d43118a6a163c0509595221e4444a47906900fe3002087c4d30dc615c42c785350b6a21b44658fb110de491403880bb28b6043c18883d907fa0cb426a87cd15ee219c198939d11ea1e441b38ae90e423bccb6682a50f25135646f8af887fb15c4052827b15ed0f66a2d86e300e20f64b7f974087b314d4182832d8b1e0f644348b08860b09ec1408ad4821f163c361959519c101c6269807128b60eac0b08087021e08941db820381aa0ff477941eba65e006c09881e711c9043e37182030b1e14d42b885b110da232c7d8810f1b920094687410f8dc6080c03885710b5e163c29a85710b6221bc3dd816b11c6040c0878d8f004a33fa087c32d054a3bc2038c4d30dc6163c29a85710b6221b44658fb10406516c03881eb021e2c8432f86ea821f163c2b885b110da232c7d8886f1b921a1408741eb8ae207ac3618ddb004a345a0f5cdc9004a2bfa038c58f0dc614d42b885b110da232c437820306fe516c0b080870fd608943ce82ad06621fc4023867d021e2c6494680d51de60f6c0f5888f00e2185c0298304821f49142c7857109aa1e5a023c79d044a0dfc1d581611f5249cc098824b06ca0054b90932f008e52141fe810f2e321b123f8c7bb0b1e3bfc26ac33709aa1eaa3f5c6e304061fac2b885af8b1e14d42d8886d119616ba3f5c5710d86396c0128d488407134c371945b07561fac40a961b06fe16b4b368f390d4614d44dc876b0eda224c18e922922b2470410181048fd71b8ca2d83ab102a586c2c785350ae216c443688cb1f6226e43758aff05022b6a375c6c311c635a2371c08702de02ec0b786eb115e233a10bc58f0ae21af426882170a6a0c3c2d88ba90dbb596c4364217977e085c6d546bd97860c3c6fe4677992a550c6ac4515865e1cd4ae896b903f20fdca5f449faa862dca188cb210f9a2baa187c3a51ea50afe3bc8311061e1984ad641ad87423d4a043c1ad2ad6021a077c29d1c91021e077849f010e007c35e85150eae3f5caf987210d060a2c1df881d100e1a0c6dd8ccf1afe0a8c15f81bd18bd145607780870a2a0a7471a451581de007c04386e30d7a1d5c0d686772f2650e428a86dd0b1e1b023abc3990726371236ec01906421b72394c32b064e3092145c32705151b761488cac8d830a4466c468386d60da464e4397872e1a0a043c08701de007c65c828d18851af646386778b5a021c0d34635af5261346d3449f810e5eaa0b6c36d0aea16441cb816d0b6a006424f919a8baf41b46b6408d90f21f2c04683211b7511ae43788790f761f2c91c808d064205346e18cad0f7e024a145c3211ac1021e015801f01de1c440d6828b010e03bc0cb858f003e0ea405d846b0e52175a27ac07f0646055a235c5a5099a384406a96cd07f614fcaef855d2eaa1c9c36e867685170a2c0158634851703bc5e781ad01de021c71a801f0b5a11ac145979288d7136c1d2815d0b1e1e0427f85ad30ba4b5c18d87570b6e1aec35e80c107f621bc624851508d661348cd883f023a13d21f0d57f19a9021e04381ad07c218d60778e38810f021c0cb8087070218d426681ad01de5d04b3784eb003e1b041d29793003e1b0426686d9145a1c2c060866b0a2a2012043c1ad28b6007c05d8635099a03540434635835a007c1f080ef0c6a1c463888cd88c6b16b40d687eb032e20dc00f80ef0c6a1d140dc828d199d18d62c7801f0b6e21b492088cb11b61fc431a48db96ee4bc465647eb835a03bc1f08e390cbe5f1400f858f0b6e21bc3dd879e8fc72b248368b9a8f3f157c394d5951669))) (q (ReplayFast.packedGroup 6 0xf5e4f78d8701261e5433788a887673e34049886f0f761efa1c6d7c505f6516c01282a710de1eec1ab887d1bc90d5e2f98b348613175c59242fb810e00947184265865e217a109cb3f061e2b220fed2c51d1e19cc1d941d587121cd47b2832f054a2ab207ec3b1071605840fe40c7870a05841d8832f054a54dcb5c82df2ba657440e381f907d1029e3f488d32d8900960129287004a031c053808708ea3d641dd85712b8a03f4943959b072207544108847054e03d20eac57104260a9c7a9886f248a075476d849e8427084c76d8cb104f234420eacb8104f20752109cce904f23542053c087004a031c13280a71eb202fc0be83bb0ae203d42c685350b6a21bc92282fb050a0a7410942fbaa2e15c42c4865685ef1d3c1d98e8f0ce61eda153c58d0c6109964b680c684272fbca8b8d5883eb1b5c96287b0818f00940538265018e3d646fa82951975031e1328025014e16ac1dc84d3010e16b40cb96190c1202ec1538f59250e0c340fa87331082031cc27861b05ee14d417d80a3221e440c88b91092226440488884f30c5a00ec3b3840d0426441a17dccdf0512323a17bc025014e021c13292871eb22312153c19709a615c4016858d0a6a16cc43787bb248a3d6494382a705ee0bec1448ae685f7578467042f789a65654aa188de854f19dc13d8af72bc233ca132c025014e09947ac95171bea0a2414d8c0e8543048c42d4265804a029c1dc854f004a029ca8b80a7032e0094b42857102de14d4269858d0b6621c43ea88730fa221bc92288430f7621b442a80a70b560ee4b0c8609061a1cec063826513720a84583877716110a862b8853509a616342d988710faa21b440582a705422c82153c12307b20e6c17b8ad885431d4c5864265814205acaf087b51cf6142c2a68489090e19f41eb9805185e0f646b440a78b5a069c01285ad04ca029a06ec0870685029e06e84d3004a15c404385ad005a163429a85b310de491405385dd05421e8c1ab9221245613ccbbb845708b2112c908922f21c60bec8ff42a18ae214d4269858d0b6621bc922886d2482506c7a98337250e19dc14a882d192d037601280dd0b5a09960db81a082ef162c0d040dd804a4a1c01283ad02de5a144dc85710a6a134c2c685b310e21f54012826501ba2dac1ec959b176d03762b8853509a616342d988710faa21bc922959b01ba5c6c0bb83d9172d037629a858d0b6621c43ea8dc907b20372132c5710a6a134c2c685b310da4904a0d959b0e3a1bba10bc3d91709083610691a6834b24245a040a7ad0a0092038d2450f7657e2012c02500e2029c14b82911811029e0128087077603d414b83df00e2029c10b81a504660a9c14e8c8284670eeca3041a5844a134c7b988790f9621bc40385710b2a057c119829d06120ed420483b7054209940d28da284cb161c1b4885d1b920994b76838c881310246b58edb1b49102642e961b1b910c263118219174d085e1dd80f50ae2085c19082851a31085ec1985350b1a0a7400c828506de0c246ad40a7804a021c1dd80f509a63dcc14b886f248a15c42ca83df00e210242b88b6d053a320c05382170cfa5d646424409804a0a5c038828518390c267838d5c84ff14d400c42178d46029a0d9c2a5076205841db8227070a574c28a4071804a0eec2b8808700e2134c07a91a105221d0414b83df042e2fe4043802500e20f7c10b8297077603d42698291050a0a941c3815f0ae2468439d8595065e2d5c1d8936f257e049c09581b317e9085e45a82970ae2134cbf486bb077603d48d087410b2a085c142827f1e0e152a13fc8790f96163c13f84091a2e4a345db427f981a0a9c2b04217870e057c1dd80f50ae2134c2ca82a5042e1e0c2c39253065e3c1c39a97ff2c6609fc16f83b10611085e1dd80f50ae2134c2ca8535052e0a140af91a10e760cbc15a8b5926de049c095883d042e306a0d9d38907ba0b7ca9b96b90366071a252c73501725ffa13fc57104fe2da426885ca84ff09fc14c8b9288130dbc41684b287d314049b742179f1a21bc92288d70e760e642c78216879749141b78797003219f418c981b15b5085e1c2836f2bea1e5c00c87210cfa0c64a9b85f5049e0f2c1a9931100ea52fa0e1cca505322fda038c071004a22d443c87cb0bfa055e14e8297185901c601288b510f21f2c2fe829100e2327c45a88790f9617f443787bb2bca0a1478381a515f901c601288b510f21f2c2fe886f248a15c404383bb01ea14d41cc858f00e20fa419584a480e3009445a88790f9617f4038836f0c5101c601288b510f21f2c2fe886f0f7657942b884d3010e0eec07a91a10e8214d42ca83990b1e0064142832b15b201c4422961b19f101c66178b5b1816024c33e80a6804b01c40128df881f70a5465540b9a78e0cbc33a929f2b110096038802519760a3462240258ae2021c03880f5061e38041ef815f0716135426988b510da232c7d880b9004a085c6d784ed1a1608941da80d529164a2c35d83db25ae0cdc4168db10b0e1022012c38b02be0cbc15282b52c66574401283b12ba607e495f94bf00ea049c41e81c3278e0edc00187f4804b1af40128b868173021c03880f50ae20f7c26a88b510da232c7d8886f248a134c0af80b9042e36bc6af84ed2e36342c6d88225076a035477980cd076e1df407d96bb004d02e603883df09aa) (q (ReplayFast.packedGroup 6 0x561c19b8d4101821e5c33e92651f52087459f4047800e01c40238025010e03d404680b99b820a746d3408d8a6a163c1cf874101fa151c7b84047800e01c402387830172161c1c780dd011a043c0d984a4821f001c0238071004a0374087829d073214d42c78d8506d20c9c2e78018821f5f4c0128d6d1bd6023429a82a710da21c446587d5045e3474779811b11da310a046c02502da08640878103011a084c14c8b60842714d418782131e550866012829d17a60f4c6c2416d8a6a2eec10c8dea81bb01c404380f4817302e429a8071008e001c01280dd076205b41c482a5065e3794be2874b1e2e235a0b6c0252f8a0a9c43788790f761f2c18485fd053a361206ec5350b1e0374087810302da15d45648b2502420e940aa8213865606e20b6c213061e0a9c1298bba81bb03742ba8ac9164a0f4c58740dd84260c3c5dd8925173502e60388047000e00940438e3d1bce1b6c59b839902da1d7c1438bd11b0234e47798389054a0cbc3a5407180e2065c0438025000e02e471897c51c6a0a9c436886f11961eec7d8822f16363434836865f1ac102e617d8071008e001c0cb83830f06163c01280dd06625f14153886d10de232c3dd822f056a06cc39a80b91ec90ad6be284930bee136c3cf40dd967615d4313886f0f7641b46c281b307c101c6012808700e238c401285350b1e03742a382b501fa2eb215ad63b1b75037618782a70dba2eb2038c00700e2009404680dd0a6a1d1410cc21905fd0376012830f179d02365e985cf061d01c61e58007004a037403897c5061e0a9c436886f11961eec11787e30f3a2e2a038cbd3167615d41874047af2602340128007010e00b429a82a710da21bc46592451f62011c03882b51b92370c16f8da6856b009415388790f9621bc9228535056a0be46f6829918c90be601282a70a6a21bc92288790f960ad416f80251bc90ad62c78deb1c8e0e641b788d7003257d42fe873b06321c8422b8d8480e3011c0cb808c808f021c0128007011a00b4153886d11963ec443792450a6a011c71b80711b4e0b7c6e04071a48a1eec0b082b5045e016c16f8b250612347465c82a524a60e140018070856b37ac59d86410bd20eccafa8d8519aa1c840634047810e0094003802d054e21b44658fb110de49143dd80471636370c6e08f55104a3b04117809d195a19f49398d0c808f00940038087011a00b4153886f0f7621b44658047167a391c836822f1b0e1e7469f4047804a0a9c437924510da232c0b0858f05f208bc02d8331008e0df41328af1056a2c02023d245004a0be402d87bb010e157c1bf84db0926011c932867d161e0dd474842f98f762cec1f0906d06fe19646c2408d804a001c043808d0ae65e7c7238e3f05fe14d410cd24110da09a2046c025000e0234187821917a50b7e1cc97590dda5ff210cc30f004a0a6c5b0408d810e035c6ef8007004a0bec109830f054e2f4c5ea886d10de232c3dd92451f621f8c4128bad16ee0e141324007811a1544003408d8432001c2a2856f011a009404382df01ae51f40f08f07032e35fc24d97d30d0617f419389a110421aec4238f73099a135c70596170d323d3a16fc219000e151c2b78025010e51f46bf88f10e8a14d409082ff074a3dec9208741103636ec2fe97612fa50866bc9800681fb3ec409182f8800f021c01282df1c82001c04682a710da21e492087cb071a37bcc0f8bd701fa57cc6c440fd8432187c07e8756871b001c04682df004a162c38842df811a001caf982df0732163c0128f070d060f2c29a872900310b7eaf98025010e0b7c01283de85bf035c1878bbb1736162c33c83d71759001e046815f004a021c1c683e91c82392c153836f10da21bc43c9241248a1f2cc0f95f52bf62f5c3908dc5076210241c3832f054a031ca9b96b905be33640e38279000e3502204c0251c960dbcafd8dc5011a362410c861f01fb03f436043e9871a0234012808707d2102406b8535054e235c4378741248a116414b8c6488b3235c39d83990b1e00941b795f500321c8418c832b186e115e1c3815f07620a949b780c72a6e5ae416f83f7038e08ac1428291191910261cc858f004a021c7188535061e2f541b7801906562d821f4c399004a0f2c15388790f9617f46c3836f0e520efa1e5c08701ad0e36012838d1bde02340cb808d0702021c0128e410a6a2f5c0e481ad066259bc6a0438d811a0e34012808701ae14d4153830f10da21bc46592451f620f7c0438bbb17aa2eb432f881517162ddcc20982d0e761c8401c82d3303a3b8a1c6c025010e035c187838d054e21b44658fb1061e0f2c6d3819717590f2e18783cb07ae0f7e0cb8de487af2eec5bb833116c20ca40de919d00fe52221e5c8151bc90e366b6819717350236be2838d004a021c1e5808d166e2cfc29a82a70732235c43c87410f962c6c10c8b0f07a357c40ea408d810e00941c683cb1c620a9c71c886f0f7648e4081906d1afe043c04643cb8c820f2c59b8b3f0b1a14d41cc801906562b721e5c6411c620a9c43788790f7649143e597db20da57ec1e58e4b1b123714bac83df047633621e5c641054e21e43e595fb10de1eec83692450a6a16341cc83d111ae5ff4195873d0e7e0f5c1f48dc3079611aa1f4d24507325ff41eb83df18ca0e64bfe809307661e54337898f11510f7e1c282651c6d) (ReplayFast.packedGroup 6 0x34641fc830f02dd1166437886d06660df41d382a504ca53ec58541538b2206cc063845702a614d40b78d470f1e323a0a9c5730b2216d4c2688710faa11640b794d502420c3c081815300fe307222cc5910ae616d4436924107d20e947b896670e76046c01c8d150f1e32221fcc5730b2261342da83f91912345498a886e83fb11642b981b3018e07f401583bb05ce14d4090984d2b3616b468a8137230a136c8c1846b89be150a22cc1b308af031c6a442179096566c68b41fd80562e545c785730a6a0a9c43887d516b207f410b440986761d1a1fccac71612275457f43e99932356c3c78d5c87c315cc6a443df89b6351a1ebc00528c10f2e5858b0715ce1ffc58440d987b22b5a002c0d9000a21f467f400581b2001468f43c99632565c65340d981b20a0461343bf8b523aa424784a0876714fc28e434f869e53e4a61436189065b1a196c7370489036643e80d885ef09ec66f40d981b200142d681a90b560ee42d683b3003e0bdc023958d01665354085827d05da0c2ca79962b07f2064e2a19066831f2fec625878f1899036600280d9018e011a080c4052c25036643e804707965eacac680d9031e00b429a83a3008e5f24bfe86bb0b0a56341c381610b5211bc27183d72d1212841b0801702160f240bd8193031a04042b28365012e1c0a06cc87d07965eac02385ad01b212a411a40d98a6a563404697c907460294c2097fd1b921cec35d83b1065e03649b7832d077d0f5e1769688879721f46fc418faa72215c2d2818e877f11bc2d484c72ca2137cbf941d9863207621dbc56908e5017e3f6805f102e11b4a3943b39eb210e21c9d605008d09fe303843884f300f49a0425b8d7617bc3a34005853a0014142804704b6341c786852e84b7011c06382971835063e27182ed04f2560435c869d0a35031e2c1947c800b0a140029619008e11ec1b78573018e26cc6848399031e0a9c29a886f01263dc4bfe924505221cfc39e866f116257d20c7c16f0a5d031e023847b0ae61e2c2d6818f046a0a9c29a886f248a03f4afa82970e42180c063825b0732307212dc5732ff20a447b897fd12fe1cfc39e866f10a500160028639000a0eec13f825982de10e2002cf5904b60014195828518190016023847b3066096c12c836f0ae61e2c2d68f35077e19f440d881d1042232c3dd9245108e57d41538235072600146874393854e05bc1d98cb684b73d6412d427f8b1a0e4c1b78573064209fa12dc25904b60e4c1b785730f1616b402383211db63cd4401881b103a208433e860311961eec42382a7046a0edc2c787f313425fec2db85390d7618bc337870f099a1c1c395866b114627043d743b7854e05bc64c83b38766563442b84e304f1096e1c98573008e0c8476d847b1e6a200c40d88211196211c002825a876755fc19d8b33072b14e432a425b8b5a1e2c2b98edb1042211c153823504b6011a13cc5850b4a11bc1768f010986101c054425b86760f1c32a8e1c800b180c2b9858f0f565fec2db870f0e56229c44882790009096612c828519f10966190836f2dca20844238573054e05bc67f8279193d095e0ae811f04ae060c12d825910190af6151839b05790e36aa594f90e090e2631e84fc86af42bc858842521550bee17d8337866e1e9c0e44337884610bc21890ba86134334bd9841d21850beec1790ca85f314dc72642df80ee04d216dc13d22a90b1e30b95708587190c0df42b58b4211f2158c1bd187906c629581750a364a020d7c1af0362204214cc8bf098d029e05393a28517199c34f870c84ef0c543554253844a0ea41bf88130d463ce42ac82c32da90876151839f0f8108663e087d683d700d47ed8617070615fc3c183a9044a17dc12f83b71072067416383db03d60ac4007972105b5084e2538520839347ac90a842b219906de370864d096209c20c5d7d710ee1a420b6c61505c903be29e874d0c1a02e63a6818a808f05b402395f3036d011e0038025036602e40238ded053a3d647234047804a001c07785ad010e08d429a81b3008e15cc15388710faa21e43e58edb07b2310a05cc5ad0366069a023c5350b1a370c6d3882910da21e492087cb008e0a146868ed7017106debd581b3800e05b4087c3ad1371011e29a810f0366011c2dd8edb175905b600385ad042605b405f81b7034d05b6043821301ae14d42c680ef000e00940b6821d043235846c38d6d0ae60dbc0e4421981ae14d42c6825302460c7c6f283690726217400c881b0a8e215410c850a84a7370c6d3857306ea0a2c14e80191b823b5c1ca421da8c205b61098197010e084c06b853501de001c0128137036605b48c2821d063e45bc3b38830843b370c5d6857330464a1c68642198e763da2109c025010e5f140898213054e21bc3dd8356842705bc0d284bf017643ea0e4c28b090906ce0918121175905b66b08b9b13aa361a087c635177503f62b9975881df566c00340dd966a041c6bf4071ad0a001a023cbd5303e37b2003c047004a01c46f7800701dd01c60438025008e3904038853501ba2cfc0cb8551039103760438025008e39040388dc5024614d431388710faa13d46334071aec2021c01280471c82001c7258573054e21bc3dd9245094633640388bd7032e2cfc13b924f20da1c840818ee31b1101c61bf8573054e21bc922886d248214d40908f77035a))))) (q (q (q (ReplayFast.packedGroup 6 0x21b447681b90b690afe1d6802b005a163429a83e50ae60a9c436880b057e02f422c8b6f0b4e566c3d9844d16e511662b985350b1a02f4340984d2b36322215fc2a710da202cb4283ad057e2e4c2d3959b0f6611346e442bf854e566c15f43e5805600b429a83ad07ca136c2dc886d2482202c10b8b950b4e566c3d98bb7089b1cec15042178c16085a1f2d68519e609ec6ac43dd8ae606b215fc86d24824e8c6e440b58db2138c05a84f7057d0f6e1989741113620da05ac0b50db257dc271846f0e1619f434e964b005221d425d41118cd604421ebc5ad2bae06821c3c12f06620e1c9dc43bf8fb61f54479413580d204d21decd6f020e2c9a02bc327003100be017805687670cec2e843918676117a1c3d5d7077d0cde298833685f314e417c437d8dc223aa1bcc6fb0d250d8e1c1966e86c30584293434382a6340a01cc2b300710c062cb837884df0ebc1374237846e468a172cd910f1e363a16bc38300221a9c97086950cca0eca169d84710820f9a00cc58f07320062164c4e32d250ae6a37830126c90a967d8923b10b902f626d80bc84e7136c5a9423d87b60c0c139421b976e2fcc7d88be6841b0fec3ae41fb968a1e3c5a341db8b7216d426d81b483a31ea48ca8b76819f4ef406781f2838f5a043e7418f8a6a394a0c5c5ad1075010602082b30cbe00e20c4c86d0bde0e5470d415588de0c0c20285a107b6132a020c5ad0082069a09cc4af04e1033e325852a80af015c0fd944103b5032632d85a108de1aa2063d7d7031621dc356878c808301040234091916608f2020c2b30072575c020406b8836482a020c2b300724a1c1598039008202441da85ad00d5024615283b502c20e1c40c938907b901ae19782d280830acc01c813902aa035cac680c90666031c0678535031201ac3b794a307ca0104106406b818e03241998139056600e40aa80d7019e0624ac683b502c201acb4a810b0122099c15c40cf844a0b22035c0c90272033c1598039283e055406b958d0666031c29a81c7092e07440c4810b28b201b4a25806b031e1d9c1f2418f841e063a0e8c1890216523c03586f0838f0324159803902720554067958d0b0a16b47f081d12aa2026c3b897890a85063e918920f0a0e46220c4c58d031e0a741488c06819f0acc01c815501ae031c1da876d05ae0b54a6a85350312033a09cc0c906665eaa085c21b2cd5033e914922b234e08e437a820f180d03261598039076a058417283872b1a032411280b329aa522c0e3810b049a0d8c08c40c985ca5634159803902aa0acc01c80c9076a3bcc9fb81390a0a03da064c3870192033c226836085cb0acc01c83b50b5a0b4eb5981a8847b0134172420d841a436a0c8c161032104e61ac813883c74e04385418983c6268a0aac3b510ae5634175941f0ab9026e2ef85db0eb501d602d8bde8073026c29a83d706fa163427f8153000a011c19980c703120e840908f77035a1f9c92085470f8e21b47bd85090b721cec1f884cd047a0e9c152815500720b4c77196a700ea5ed41ae8135077a5dfc2f184c4847b14d409083a1035a151c7bd873b0ae6011c0638831046b397cb1d8dca8313011c1eb800502a6026c199837d09fe16b40c482a5046a11640d085852b1a1414b63868d047a3c0211ad59b054a011c06383330a6a0df427f8235054e0e44436886f1f6a232c1a183bd15a6587c56743bd854a0cccae883a706fa057ca6a95d303f21a321a1c2a710de491402d4189808e0f5c00281530136031c19985ad021e0ef41a1818908b326e41a99749034106262b982a710de491427f85350b5a11645b98bb9305a6104390873b031111660468be0877b2edc0468bf286870d0c29a8235054e0ef44388bb90faa0f645b643e98f0a169c264405b97ba016c5bc4343976a02345f841898ee61dd4335854282ab040c1d0858d09fe06b4090854702aa3dec18c873b297e607495f402588f6009204dc0050686026c1eb815307d2062222bc46f09c616842508efd080a073e0e78f0087d3054cb4285912b821fa446983e8881315cc1fcc27b19c10fa604384e3003e0fa4a9c86bb057d0fa6aaa81f083130fe4015818907d215cc12d96211cbd0fa629883a10b22570419c81fd0fd213341f587d91cb90626043802b074206241f443f9818e021a1f4c5912b82490443685b909ae136c70c41898b22196c2f780c10d76062492087e910da234c2dc955509b639721dbd4c1037d026e1eb8153000a026c1db42bf8e121c2c33081ce813716b40d0808701360cec15f409b810e16141f480c7046a0df475e86bb0b42138c19d846f1dfa026c0bd43e98056007c13d8b82876f0a245ee439197de0ef45f942bf8a722f1a0d5d5390e9a1b3c0d586c9091606fc3338770856b138ca2e42658aea2b2a12dc5731cb508d62b98bde83fb136c19c41b58aea2d120c2c575160501c6c23807082a733fc00283d7030a054c5c681b30776115c17385731ea60e444dc4153971a054c2d681a109fe06cc0af858508ae05bc2b981b5081216442da984d10da490446581fc836b0ccc1be83a7054a06d43aa83b7001200e428882be83fb0ad468c4185800a0f5cb4281538366031c0fe8b8d02a60fe429a81b3018e054c6a4859106fa16b40b7823507d2096c687818504ca0f2a12dc11f04b6576a1fccd490ae616442da984d08b2) (q (ReplayFast.packedGroup 6 0xc1d783fc814b37dc01c80071e8e029406880d71bee010401c8007000a5184054c5a5076a0e3c3c1858502be11bc2018ef306fa11dc2b685d5025a0814a7480a909ee576430b822c81a3029405a8039000e001433c8db11b92181407d40a5800a518405294611bee14d427f80050072001c2d680bd81aa3bcca0f812b024e0fdc054847120ce11ac36640b58072001c2c2800501a202f406c8185016a0b9a0c2c5730a6a212401c8dcd032e61345f040bd81a203640c283750ae600e400380050b1a14d4153886f248a1e5c33e88d9017906160b78197020700e472e8ce3117a1e3a05ec5730072397405e8ce281b300e46fc40d18196034403880cc81a300e406580071e8e3822065c0cb019b00e472f40cb8072001c00286050072397401c8c71051e338a02cc3af0716057c112889d29aa02cc12488ad0006012c02c823c814b5d6c06b403f8716057c06686d9044a0ebc44e926903ce1fe4105824a80331684ae780d303650016052803f000a034400c8103019601c4016818501b2163c0c995a70f7621bc2da83b30e8d064e00c81928207006408140cbaf56006601f8039000e065c0688f47014a00141f08d1f06d20c9c06580190a6a1d1c1d980d681a3032c2c780d1014a00fc0028185036221bc3dd95a7032506c605283df0b6d064e0528b028207029401f800505a22c0a068c03f032e096401f81970196163c05280050a6a03441f08d1f073217e2068c03f0072001c0cb827e81970364052c0cb014a01c401c800709c600fc0cb81030746163c3c0800501a214c429a853902de00b40c9815b2b4e0dcc3eb88cb0d8e331c1c382212a1636d20c9c5390072064c00340d181960294038803f0072001c0cb97b509c616a408183a30b1e00142da97fd10de1aec3dd92452b021284ad380d1036205bc18241b180e25ed427f8b4706ea1e5c33e8282814b00fc0658197020600140d880a5051206d2052c58f03b614d42988395074602942db8b451c32393c26684ab2b4d06c601f80cb032e040c002886d10de232c3dd822f2b4e2d12065c5ad019606a20c9c33b165d032e0818193072a00e400383a3007e001406581b1054e035c0dc86bb104e23543e585fd076637820dcc4e30b5205849f58407036506c601c800701963d1cb028408819700e4003846f007e06c4298853501ae06e426f84032c9a196c1f183fb0f121b9432180cb038906e6c1d828707d506c60c985b909b60a146fa41938072001c0c99605036106ce25084e30b0a11bc44a8477080a15b405484f7039d06c6081803f000a21e43e585fd2f41064e081886d119600fc00288790f9617f41178df4820700e4081816f03e1040e01c803f0326040c0024193807e065c01c82851bf1063e01c810385a22d2201fd45b007e0e4c081886a83130b24ae74103a8b6040c01f86e7008e063c1d2818907c227246a48f532c0a035c647833b0602135c6954189807e040c0c783a5008e16140af85910c161fa446987ab0d76064c06b81890ae60ce4266846f0b422254bab84568313182c920818883270f74b0283f8831f00e46a580470072182c920886d1cbe0e542b98e1d30460cec0c7418b86760f1a0a9c0390aea2d22081c047031600fe01f8bdd007e040c0b787ef1719040e01f80bf171a136c11788d3108e3dca05fc03917c100fe05f8d47020602fc023819302de00fc01684db0b2200e41f085b710de1eec0a983cb0b220e941f0829d1a3e0e042c2815f09b616dc43692d70d760c6c060846f0b421dec2b1956f00121d1c28981ad88ee02a40bd93bb20cd054ead38152807f011c2c187830326136c08180bf007216b40d681851a86057c1c7846f0b4215b427b81a7007e16e429887470bde196c16b80112672190c0d88331114100fe23787830b06057c43692411196158c76c95550a421aec01f41ad89b60e942c885ad0b6e3db418d92d710da1cec35d81a1007f4904b33811b018216b406b803f034d064e26d8021020702fc06cc0391a9502fe02380bf2c42036412d81b50c0e0bda06cc0bf06721334c1185310c161fa44699621074216441f585350d8e393a05fc0bf0072397205fc1fd050206e201fc3cf002100e601c81ad000a5374023403981b206b47ac803f035a011ca6e8039087100fe0d68f5902de00fc2b98193008e53540818535054e0a7443887d511e631b201fc1ad017e007c72882b30b5a00fc02341938326254c0d64193807206b42d6827d05663d6402394dd007e10e2045c78f197500fe2c2815f07d25354059844501f2022c38c92bd007e1edc42784df096a064a0d6c03928c10366bd58039a50e00e43128046807306cc01c8005035a15cc0cb853505a20a9c436887110161f54b0c821701b22bfa10bc5ab032e5864304873b05422c720d6c1ad036700ac01641ad807216ac0cb80052d0a14d41688b0904e6586430485b916421cec43682a3063e0e6c0919258807300e4b4281ad02a600ac016858d0a6a06cc5d285730b6a21c43ea8b5b07b2566c5cb41b38c16608c920857310da09a46d041ad83665a142d682bf003e00b429a82170ae60a9c43887d5035a0684a6a810311e62d8a0d6c2a710e21f5429a8121035a6134476959b1819085e00f802d05a214d410b8bef15a22dac26d94d5065201fc2dc810325a5085e29a858d0242085c3f392410faa) (ReplayFast.packedGroup 6 0x11c0258535005a15d42c780052b4e1eec43785b7099a136c2f883eb2a3a2f72029c67f0b6d012e02380250b1e008c00880030a6a05bc016804b067614e4597404b800607ec57940258046004402380cd0a6a05bc01680250072062a012c00500720f1ca8e81028047016c1c18011004614d40b79761004a021c2c187a10e42569c3ed8809058232bc1468c38804b14d40b785ad0d660bf2011c05b0022000c29a804702de611c5a2829515e5007e112837f055a079c08c8fa900b20682008c01f0b1e017c00180112f6a007c2c785b510da232c0118047163a0e7c7d897fd02de1aec5a38af306ea024c0fd867d25de0e340258ade803f004402380050072007c168802d00be569c2c887bb10de16e426b8be12a3a3872011c00300225ed4012858f0b6a21bc3dd95a7004a000c00897b50b5a015c011802d07b62c9a011c00300225ed401280570226163c2da886f248a21b49208047000a2c9c5a382ff06ea024c3ca8acb0cfa1c84198805300b22bcc146802280b305841d7822506fe49cc1b280b101560aac1758211004d0096008801f000a0b44016805f0b225d6c05f401f800600e45a44011808e000c012858f00b2022c0b7801107760da407a83270a5a268441086bb108e06240ed4011804a163c02380590116017c0b787810b061e0c0018005002215242bb8b41163a2bcc1d4984707060e7c151837103b621b492088112c1e087c132823f02c201c2008c003008e009402c808b0b1e017c00285b510da490402d8b41163a583c565801101aa007a045c08b05a20a940018b1c81170b442c78003011621b44658fb11639022e0018b27308e076a02fc5750fee16d202cd76100b5015e1b48056804b00941dd805a804b000c0a98047000a00e4012805b308e01643dd886f0b6a16e42c8846f09b60044733837d17e1016e00197aa80b3011c012816f007237e4c2395a7000600e41b340258006063a011c00315bd0086a2d80038072001c00280212bae008400180410072001c01185350a7205bc06b8d931aea327c2c782e50f06100a011c02300be0a4414b886f248a000c02081c30006010401c8007000a0e2c1128605016630bca8a80fc804700840cb8041000635cc14d8c208043001401c80070042008c0018041004a2dc41468b5a804b001401c800700420164012857300b500960108039000e0014012946080b300e400180411b2500860108003008201d404580050082000c01080750b1e00e40038ba30f1e2dc40b7808d00b22e5a045c57300060104187816f1b1e000c02087fb193d01d601c8d9280e311bc9cf4021800601046c88039000e032c02080050b5a00840d39761015d00860028039000e181406b85350042017e00180410b72136c6c740218082000c436924105fe2dc414a8ba2803f1b840804019876a0fdc0f3926111f20c5a001c039000e006400280030776022a00cc01900060da41938039000e16140af80050042163c2fe89a1103a1aec9228071003e017c03a85a508de3bcc06a85ef098e584c00484ac80bf000c03880410072001c00285ad00be5d72038c0210b1e000c2fe8821108e0e6400c83270072001c00280d70a6a19e47b98697014a01c426d8e5a814b136c6e440718b5a136c05e8bdc80bf5d6c0544021800600e414e8e5c8033000c0be8232800700640018005004200e40038023032e21aa00cc019016a15cc00280210072001c02dc30f00b5006600280210072001c00c805f0006008403880b501ae19e405288490005017e0018021000a00e400380258702009402dc0d70033057c36c8018804b01c401c97410469008600180b50b1e0084012853502de065c02d8bdd0f1e2de202dc0250a6a05bc06b8021016a14e402d8cdf051a31b202dc5730b1e136c3c785b7041a331a012c02106ea15cc00180b50b1e00e400380050b6a024c437867d248a23643ca87250e4603240cb805b0b1e16d443688cb24821e04012815d074a3b64b3395551f7206bc061811d0c5e19bc02f40c9800602d401080050072001c1ba80930cfa23642b9858f0b6a21bc922886d24820bfc064404b811e012a064c19700b502960cb8bb68043000c01c80070b0a010401085310a6a035c0528e5b07d60044aae82d70ea2199420083310a56553ca0a8032814b000c01c80070a6a035c0cb816f0082001405280af052a3382052c53501ae05bc29c800500060cc444c83810072001c2c280412d5a0294670828d18dd0296198801105ae079c1a78c528043000c0cb802117ba008405280c90006010401c8007000a2f7c057c5a108de0e041d485850f06004435384770bce1d442028155015e088c21b83c48193029400f802106225d8400140a58042000c05a80d70cf202945f797611769029601084db000a00e400385b910da232c052829516f1029601c860500b2086a010c003016a008406b8039000e1614002846f014a21b41ca85b9099a136c72d8e190f060f8c06440a58b4200e4003846f070216140af92410ef6158c76c8009080e144c06081ac8043008417f812109b61f9c3ea88ed18d9000e0528002809701fc02540a5800a00e4003808babae5182025c1bd213d000e05280b50b1e000c29a816f011637d2001c0b50b1e02941ba80930cfa010401c8007000a37d43c78cbb02de0e2c11280b329aa094433c8da90096))) (q (ReplayFast.packedGroup 6 0xe410140ed87ce187412e40d98716203a06ac0bd032e0a0a068c28504c902f600881bd01a20c6405e8a6706925b62068c0bd024e041c0088113025e06a4198875525da085c040808f20f902f609380d9042202f40d483ab01aa081418f80ed020e0b3cb7086210cfa034406a80bd01b20814b7382a3063e0dd441981072db606ec3eb815b03521dfcb4283b3015302a4045839f062d03b605096e70fba1f44267808101da50fc3e940d981b204a40fe828901a104a606c80bd024e03449c382dd031d0366aeb80d903f90146aa5805081b309ec140818f09c602f406a837503520eac008817d06fe1a9424a81290616044c00b84f9055a07fc0dd824f0202055c04e82e481ab00440c481bf01aa03620c4c0bd002204acb7086211b1e070cb0d80d986860a040c540d5802204ac05e95d705ba363c9c381c2817b02f412c80d501b204b205ec0d5017a062412d849d050d04a60948478831302f416e80bd1e1a0c8205ec0d5017a027c0c440bd81aa02f40c4c1ad0322036606c8286817b0a5405e82872bae036413d826481b3611c0d440bd86ee056c06a80111c6a096c0df810702d21f5c7ac80bd0f0200440df829104f6071406c975b06c608d418c821c82a702840518af281ab0a1c06a8011037905460e180df84f60d0a06ad69902a6056c1b98eff01421f5c191818901aa088c0e481ad05460b94b42828b2e0202d206ac47b01760dcc77f87db0faa1f743e885790142078c7ac810706e607b477980d503520d8ca1c811b0632054404080df015208cc75d839f043107b60d483ab070659b418c8337023607b40a8807d01021b342738272866f0044a3380c101da020413984e72e21078e26684cf03c60e44139c08b04f602320f1cef303520d8c36c81e314610626191975b030b0614139828d0311061613d81848647586c24e832184ca0a040aa4153ad32054c12c849d02fa2bcc18dc28d02010c5e408837f2b850a2e3c0877f016909de14582768433056c18f82a3043241b2184c59b0a7a245a180c2c50832436210ad1a3042a5dac85142c5841201ac2178417218d01ae219843100d5082618497b3086a107c902417986020b1410481788623145c21d8ece861f41fc841842521090c3628997ac860b0c1419583231b4d0c166218321186d0c061628301084e103c8634301a176106c8f241758a7a0cc43aa877902ea14a4ac587750c22159cb9e411589f20452122c53d2a7202e43a687790eea184412242fd9a620a146f142fb838602ac0f48679035d0bdebd8855485d7041c1df924e830f165c1d294b5030d0406080819702dd0b96083970905610b5e270857d079a3d12168d80f28222302164c5db2d81058e2be945c822f058c08b8302857f3a147934117805219f40af81610016045c07894df209103c608b80f106be0d34014867d1e3504ee23880112dae04ec2e640bf85360a0414680bf015e094c055418585020612158c2a3020e5c7a156c4f92abe07fc1a4824a854f0d24b24400380065da2152c00311190a8600185be851f000c5f1428780065dba141c003288509fe001968684fb000c73542738006324a134c003172109960018d5484b7000c721425980062d42128c0031a2508fe0018b1e847b000c6b24235800636fa119c0031b7108be0018dac8447000c6eb421b8006376210bc0031c2d08460018e32841b000c5ed42058006371a101c0031be507f60018d4483f7000c72b41f1800639620f4c00319c9079e0018bb283b7000c5d041cf80062f020e4c0031c0907160018de88387000c65141bf8006360a0dec0031b1906e60018d94836b000c6b841b3800636720d8c0031b3d06be0018cb2835b000c677419380062df20c8c00319a5063e0018cdc8317000c61541898006305a0c2c003180905be0018b6682af000c61e4155800631f20a9c003165504b60018b388257000c58a412780062d0a08ec00318fd040e0018c6a8203000c57140fd8006315a07dc00309b903660018d3a81a3000c72a40cd80062faa065c0031c4d03260018e068187000c5f640bf800639b205ec0031c8902d60018e6e815f000c6ab40ab800633c2054c0031c5102960018e0e8127000c6bb408d800634ba045c0031991021e1bb882280eb14f47bf4071a27645940a091be80bf0894b9b925c80b74b6c02686b680b3183ca0640578f0e1e240df40538a82174c334830d075a0ee4953404f868e5242025c06d0815011e25c85128083119c24884648073000ca4f402585f60cdc01281c9084e47ca012c4332fc1008e00194ac8043013c07180eb20dd007e2cd856c8023000c0f4400780060ac465940058e2a13f2001c041000a00e400180072bae0082001c011000a008c2c7801f0f1615cc0018d8f004a0b9426d8053193d000e0088003162e0a6c56c401f8046163c0088047003e363c4438c9f0a6a05ba012c1571add007e02380230006016ca2d81610072001c2c780110006001406a8ef30b52007c0b780252eb6196c004804b0a3e01c42c183c8809700e4003846f0aea0044b0984c30d76133445c8d62804b565c650401f8072001c2c78011000600142d684ff011a007c1e484ff0049007e06a81610406223c1b0801f1ad1011e0088003162100961c185830f0611bc77981910f41008e03a8011808e004400183d7000900460118011004a) (q (ReplayFast.packedGroup 6 0x2261dd808902bb057409d8e1a82bb085c1cc81990bc22cba0a9c4e105ae4ffc1688f9c82a3066410b40cfabca382a051cb2f0c6637846ba8e0b006a15e439080a3019d04ee00c829d1c3104be09783a50b2e378403f8633003204cc09d829b1c3d04ee09096a1065235d2099c19d10fd04be0978b2f06da0cac1dd8fa101e904be19583bb01ea0f4c0af83a51eee490440d890b0fd2234c7d08fb106d636d40978ccb03aa326a097c00912160eec14b8285053a04bc9298c22825f34cc00c82fc819b0a5c62e40518aa6156a019c3e72f62033200cc78b0dce0064011857f006604bc0288034825f1e2c3738019004618cc19a803282470c3c091914708664522091c42d084e454a08ec0bb025a43ea028c76d0ff900e605d811310fe04b40e290f8806700cc3c586e7003204ea019c11d0f161b9c00c80232a3618cc0918541011e00e40cd8199026600cc097811302a221fc040835680671e2c3738019004600e40cc951b023a02ec09181330a8218cc089815300a215fc0cd80330cc21da43b181df0f4213ec1a586632f19054e3c586e70032008c01981ff28ad047601986a1023a1c0a099c78b0dce00640118541006604ca01cc78b0dce006401181230a8200e42ea82d3033d04ce1f397b12d06515a01cc123006600e40cf8fd70ed21c2a01cc78b0dce006401181230a820c24a8d86331fb600d4c23954b0ed2067409b808f0176044c09981791fa61e6401c8c5e8267044c05d8137175621fc09690f082471e2c37380191272008a01cc105007202d45ae812316c902d6090811f187500e623f9134803300e42bf87fd003200cc01c81e10cc2171c385401980325d840cf4019807215fc05a869b0d1e07e435186a107a200cc2cf81990762044c05d80190cd61c0433092cf0b92077c02887690ede13ecb9587490f4256b41a58662803302d401c819b0d465e340998039016a1a84351819901760f44089869b0d1e07e4019870b0f863b1402880190b8e1dc200cc161016a1a6c34781f900661e0c397879b03be09bc1158018826700e405a86a10d4606641e8819b0d361a3c0fc87790a8214f4bd887730ef2552c0994151817643d483e9141227a10b40964133811e02ec089812f0266041487a907d010204b2099c0bb00fe1e6478190631fa63b9c096412f825e0cac1948d6e825f309c1938c4480735d8405a86a3007102d6aa29761016a06a208ec6610cce00cc41595e70e5e0d2c1db40b59e9200ce3c586e70266008c05a866103c200ca05ac1510f161b9c09980232ec21a8c350815307a204740d4812f0936161c1c780b503c21914b568462825f1e2c373813300465d8434d868f03f2150c0d48587071e07840d384370c8e04bc18941538f161b9c099802302a21a6c34781f911f61dc20a8c11d0e19000e00181bc826715fc3fe81330df61da4a2b41338a820474a8d86330afe04cc4158fd7006a1e84089834702a6054443f812d0176023c82f80eb21ed054e25e8645306a166c0ca819e82a31504099882b28ae5ec408e808f02f104ee2748022823b0474099c72f0e660c52096c1531989047637e8109aa8a613ca2b81a881a303442ce956507763102068c285250e0a7469840cfaec236d2066c73328ad032637c922e813f059c43f924f1af5010605d86cc80675d840d44007800e08f2011c09f008200cc14381a91e0e03340118011019e4a1c0688291039e04b406440d1832602f417d40cf836a0a440e140cd845e0a440d740b59e8e11140e3409f808200cc11181c9019a00440d98133050e19e405a8ed701a1010601982870082088c0668f59050e00440d982a3032e09641b9810702b602d4145839f019e099408483450f9205a40b5809d013e096c45d81ac82130a1c00881b3019e5b8c13240cf816a0e7c145831f0546065c12c8373020e0a1c06781ad06fe042410f811d02d21f5c40586b5026702f417a411d835a0274050824f04fa096a084c37305460a2c05a839f019e06b40ad8345057a1f240dd816902d60274af4825a819f056c04f82212e0501060088287093a0102051d271058101060198041014602fe0c9819715e502ae0ed81970255028e0208033063501060b381a1008206bc146815680830a1cc238041038606443da87d710165a1405e80ab0d6a07a2020c041051a062a020c287308e059c05180bb020e5d9a019c287281607ec05f984700660044020817d02ee05440be817703fa165c97887e502ba1a240c74041846a094411e94710fca1eec3da823f1e0e09ec0d7403382fa06842c3947d02fa06847eb858706c60c6473a83a904a602fcc2383830f06078427584370ec21dac24d813b0da600cc3e797ef2d0204cca748365023a09c49de80cf0082031c06b823302120a92019c17d034239d41d483830f0605c4165844500660d9408e827120ce4ef406782f908ca035c0de81090465047613381b70c9d02feb4280bf023907fe3b4870280d70824162806b060243120f6c0570459078e0ed832902dd007e2be846f003d06fe0d981c3025618840df412d8cf202f407a40a38146027c09641538462054c04f8b2c838b07140a5814120c10716878814520bd06261f98502828f363c0838b448253438c37490e481ab03540948147029a44da094c6d522b103568ec9143028245ba05ec287017a065c06a961b0073) (ReplayFast.packedGroup 6 0x4bec32e80fa80c3018417888b68333004cc0785fa81570224055419183ce09a40b7806b2c6105d63e18541105e13c4338817504d506265b18183052e2ef20c1c20d031219f47ed8bdf03062ebc198819d159620545bc86870d162f745e788010afa56cc390882f02a506265b1818917be00640c84189841a060c5d7819d15963cc440a8b788307060c5f083ad16c657140c8418396c6060c0c4819185362f720c4c33305d208345b1865f09d22e34aff964283072e740c18b6300d62e74106819d1596044c0478107210d060e10680550cf22f620bcc645302105d638982c282db219433d40fb881a03ea01cc42b007105ae329803882d310b401c4165885200e20afc4cf0071057626c803882a3109c01c413b884a00e2099c431007104be29b8038825b108401c4123883e00e208ec41d0071046e20d8038821f106401c410b882e00e207ec415007103ce209803881df104401c40e5881e00e2068c4350071033e2198038818f10bc01c40018832000205cd4e505ed016637d805880a718cc008402b8736095a00ec0d1003a033c06885810056245401c402b819e168c29e80d10b02172413a835512a602e429d80530e9a103407784b7005612bc9a986bf113e4bf406340df884600e2015c0cf0a7a14ec029802b0e9a0cd43ba40d192a600ac0cf40cf817a1d0a029c011048a1d3429e80cf055e014c05c827506a606acab5802b01a214cc91e8438819f1d3429e81ab04ea0d441a380b92a72033c029863b0cda1cdc0b640d185aa1dc4029863b2599033e1968770819b139446685d2819708941bf83a906c901562cc853d0f7a0fec48a84e5119a154c06685ff26961d549a980548103020401c4075819601d4be140cb819603ac07297828197033c0a680ca819f420c074905e819b4d2c2ff8755031a5872065d7cb2215011e2e18046818b00fc25e870a818318fc054c0470815029684180e320d5028e8be80a30282052c84840a3a2a244d40a29082804b00942348038814307dc40f40058976011c002409fa48e018204ec039024648dc39640938c324c2a046c2472971000607d82a1109a00042b54089802202240d98019050d022e14681c281135134008809303860dfc04681b101160d0c04481db02ce02f40dc809d0fae202c40a966d0316076411e409d8022059c001924e8127004404580de811b5134b42828681170a1c04580110112586c0ed408b80220a1c3c5808903b6059caeb81be8113059c0d14087820e327a042c5410cd6062203ac0eb01ca4412035c08500710176233806b007100fe231817900730224045819b011601d401f803900ba2cbc099816b010e382c7868cc680eb00fc01c805d165e027c01c805d165e5b9c70d403f807e18cc045403f978e00e402e8b2f1c363d5404e8333007e57849cb8e0b198e5ad469596211c3226e4352804e807f043c70e4039811600fc01c819b011a2e6201cc0750706022c01a81c1007e1f5c465924100ba024c0468d7d1db2599caaa80c102361aec9978f9d1846541404780390ed2042a049c08b00ea070401f87d7248202346be947119f50236045863300eb022c3eb924100ea024c046407580ea00b4050808b007e066c5cc40a1811614f40cd95390142197c5c4827b16ea13a413b40a180ba2cbc5e6837b0fc223247bf80a280eb00fc3eb9241005a00ac03a8db52c1e0e7408f8d7d0306031432f8d3480eb23bc015808b007e1f5c92080a91af900fe3eb9241011600fc03a80a1005a024e9d182ff01250286046808a812736d429d8e1c80eb00fc3eb92410116066c5e3808b0382387417f812f18a900fe01f8db50116024c02e8b2f06e61f8446487db101200ac03a82c10e4200d4050819b01472f2c5e2939d1799028604587db1012017459782c10e4200d4aa38373063e0a8c3eb880b24821f240ad811f073a583c13082f3068a060c69a81d7043e03041d4826c80eb01d4045403f8116024c29e8f7f0a7a0cc43aa87790eea18441d382b301e614f43aa87790eea18441ad805d007e028c39c4093814a024c045853b1c3a02843c5802d0fae490404582ff01190296159805d0226022c0998093102a0cc4400853d025a02ec87c90f5011e053c82f40a18126022c15987d7248202940508e2103361d645e68e2f0153599c08d859902e9028604980a50fae4904045853b1c5e0bfc05040a585660174089808b0266546cc23811c8143066c5e640939b6a5a1404587d724823874b07808d83362f1a045c011050e01745978093020e02843bf96e7059e1f5c3ed867d1012022c0468db5066201745978093020e029419480fc814b08c48a1823b1186441a046c287012602843bf805d165e5b9c3eb8107059e19f43ed880901160dcc11c82b081170174597837302b6022c40a837f1b6a0a8c15881bb0152092c0fa821f2a160232050c05d165e024c08380cb308e029407e808f014201fc83490872e425cc202ec05d011300fc6f0405d833a085a01fc03f01a2085a01fc0cd052200fc14b8bfc807f04ec01f829718b500fe01f8089019e2cbc1b7815d1b6a01740a8829716bd05761dd80cf165e057c00492531881033e0ae8db50a4a20743dd80cf103a1f1410b415d82ba00241dd832f02ca31020aec03f01130a5c611403f82ba02245978bc706d20a742cb8285072e34ac6da803f1c31)))) (q (q (ReplayFast.packedGroup 6 0x20bc00341978d6e001a0c9c8a5000d06464448006831f2304003418b8a06001a0c3c5d3000d00d601a8006830b1704003417bb096001a0b7cf9d000d059e7bf800682b73d140034159aa62001a0abd32d000d053e2cc8006829b14f4003412b8b36001a093c541000d04960cd8006822313a4003410d89c2001a083c5c9000d040e2e280068203170c00340d78b02001a069c57f000d03262be8006818b06bc00340c381920b8490f40bf8b7a001a05ec133244d02e600388891f3a14f445f40af815e02e486a813b21bd02e60b48151243902be8fd90bf019e47ba01ec00727fa00f436f929c815b001c2cd80d30afa1bec15a94bb1e89029e2728006811758bc131814f0891022641a80892cbe425a044c14b028a44da03fc913000d01d62e38006807700eca5e404f922a001a015d29d000d008e0ce8006804348dc005943a803b04943b84011aa124a14a18805c800f06a4143801d000e02f40c781851cea06841d486d902ce0e0405f966f11021c2c38487650ed60d64307866110f607b2003c2870352006400e802d000e063c0cb8021024e0224b73810703561f6c3ea815902220612003c287003a001c36c8184800f0a1c00e80070056064c146816e800f0a1c00e8011071a008c00c802d0e1619ac040828f026e023c09790890366001c18f808a804720dc0d4402183f60a1a00ec1a9102a0a1c3738023035200441dd801d024e068409581bf2dce06ac3ed87d5004202ac0ac80bd05cd008614386e7004606a4008801d0256049cb7387e111921f6c3ea87d7119606ac0d083ab06f615ec0df877f1cea0dfc1dd867d0d3e5d0c15b872100420b9c0ac84e70cd6148c38582770d76013c3b8853105d6040a027c78702b61cec38d8365043e013c15188d10fbe02ba027c21b041a164c13f87ac8043007405e81a0803b0a1c053810d014e0a1c02783f50d4a00740d4807f032e0044047802100ea0c6405687710a6202e40f881890056061c062803f023e1b349de8157089e2462056c2870022013c37380230f16049403a876d03520f041438011014e013c010808f0d4a065c73a87870e2e02e40658241004a0b6448c802b02dd01d614381a90022029c0278021011e0fd40cb86e700461e2c1bf966f0ee63e5409285e703de0644a61802b031606ac0e74021811e0fd403f819706fe19840e683790df6082c05683c506a20d4c43d8769004209244458074804305c4192912b014a053401040ad89ee1dbc3b580d70e3e13ec153883d064a55d2027c0a70352065c143837f002202ac02780c30cc2199c3b2876b015a0d6411488fe81af532cb7b96f50bb205ea061c2870e1a1c1401586d90352059c0808197050209a2027c1a9011e0dfc00882872cde0f14a87831d009e5bdc0c8802b0e1902ae2738ec6814f06a40cb8137051e035c1438011037a139c335870b0d76029c0f380ab03c60a8c46896850185029e14381a9032e0a3c09b81bd09ce19ac38586bb01ae0a1c10181f1014e08120dec0d7035201fc047812f0a86424a0acc081025e056203fc19d00fe040a051c07d01d6028a05fc287005602fa0d7c17d034e0a7c0b49228834f034401c91fc82fb06bc86d41778266042c06f90b482ab05540bb900d01a23a620bbc133018e3a820aac1db1d3904e60e381bc805713a409c8185027213a40be8155005607f20aac4e902ee069a015c21109d20a2c09c801105020a0c0c5815506ea00ac40a815680570a8c18f802a827313a40be81a1042e0e04ba084e9042e0e041d484e70102084404783c5043204e4273808109c614c41044219863207c40c3811f0409085e274940a842313a4b42940a841b063c1284209835a436c96781e0831f06a440a818f051a040a0fdc01903f506a60d481f9034d080eb42942883ff120471a409181220fba0fcc197034506fe0df812683eb05740af8e3483d312b4c0841bd837a47c20f2c01325f907860f081230072479a0f0d0c901de430207ec0fd2419018631b806082530b6c09441df83be47a485b812323c1077e0ef803901fa480a0efd0c301de432a0edd009019e40820ecd3a51e59075e8f890d702d2487a0ead085021e42020e7c1d5039e054409d90b083ab4734857816923a9073e85580cf239d07268bf815122e505ae035816b2199071e0e380e5023643020e3d0c902a2479a0e2cdc90682370c3438cac81bb03748fa80d123f103760b48039244d021e0438af28007000c03c80dd0102057c86b4129a42e481cc1a9180800701e4967808121c2000c2e3808100f25ec496780030b8a1ff40a38129095e06b20e1d229019e48620e0c1c123ee48640a890da838307048f881332181070606f803921ad06fe08380888257022409541bb835a06ec091812d245106f686b80fd2411032637b80c8805f0aec01741bba192482490785c701a24832069c5411f310306270859b0afa220caac86d90ffa13bc069811705ae1c2c250869d10ea03020dcc61907a902fe0b7828d017d022e045818a83570c7c1948156834706ac0dc961b034506e60dc828d052e32ea0dccc45052230040d1961b035506de9538914836b020486b41b3a1161dbc84941b18176089435841afa1c205948604139896204e20d6d0db21c204748644139a77a04e20d5c1e5050a0a5c60941a383460a7414b8c6c834737d414d8c4481f7) (q (ReplayFast.packedGroup 6 0x57a015d0c1019e47f2014c07500061dbc093814d00da030c01e93b12952093466f81f5046d005e001812700ea1dbc0478184800701d40578003002e049c0a6803f0ed202f40548029087e3f5c1668193033d00a601f80af000602f4307814d024e02a431d80570ce202b433e802b0ec61da400b862b110a0464059802909f6067c00f82ed1f12064c15c40a988de04ac14c8190807f02bc0018017024e053405a803f039e00bc0e4813f0292050c0548e950056007c9b580f92f5900f60369411007a05ba05ac0af016a01b4033818e816b049c9d88003015e0324427409d81ca0272057c0af002e068a057c0b5015e053400b815a82bf04ec870415b81ea04840c44149839e08140a18e9a816b049c05a807526aa00ba057c15b00ea049c0a680b51fa61d8c189942f0292005c298815f0d8a054405781b282bf05340ad8127016a01d491b88bf285e4dac366415b80ea05240938153a30604ec8c44149800645d205cc0531fae044a05ac127011e01d400181d2815f057c1824003824e02bc03a80b500f24b3c95892db02f2052400181f9030102d603a80af024e02d405c818482730634847412d825a45e406791768173010c0ef40b5824e4d7402480b51f12064c05c82cd02b502d60938017015e11449ae8049033e1754a6a81910c56056a057c0af029a049c49880b5001654d4078c00903f502d60a681271262032420594110bce176c0b7850d120902be00b8e9481531b14052d07f0276421200bc1e503aa01d409380230272005c0a4803f02265344a6c97f6802f04e408080bf0046079403a8127029a029449880170ee6534492493610c3a03c4a08800f06ba00149d4401792620c4400b800b0e3254d40e38152814b079409c8127029a3f4ca6181010046075409280750392073c0a1813f015e1924205937b1cfe39f405480a4815f073c0e48313015e02d41778b5c8273008c0f28075029a049c3b18831027222fc91b81e7002a1b320f3c00b26ba065c0b780bd301e17dc16641398ed200d40f28075024e04e405f812526ba4b3c0c78049001a056c23784c10bee1b6499b41e5824e023a0f0c1ed22f505760ae814683ab053409381d5024a07920eac14d00ea04940c08127026e0e9c0f0813883030534009812726ba06020e9c1270271071e0e380811d69071e7d4801e829305240bc418180ea00ba0a4c1810d8a04f40a4811b22d506d6283818da12a043c848418182f20604362813f212a043c847417983aa05e48a6811b22a505ee19782e282f307540f780cf2295052e24697b0805f00bc9fd81850a3203cec0881791262176c0b783ed001e40d2072c14b01ca04ec907409da3e203cc90f407783e2071a017d2dd007e14640bc802f00ee06340b74077807e14640bc81e701020c1a017c03f26ae4c5c28c98110bb63f4c220807702f205ec09b801326763a343b682e903a60274080802f03ce06d2017c12b08de213c00f8efd04aa08147c78e9b2346403c80c8601005d08161028ea302763a4a102c0cf02a23f520f3c70b03e905ee0e7803f26ae4c5c28c98110bb6225c220807702f204dc16f933b0ee60aac04e835d2aae007c1a383a7033e05240bd97ef0d5607d486b41e185be04dc15595568393079c0e48169019e45c2096c11b025a45fa0c2c20503c2061408d90e0840b487c904812d21ad080e48c90e121ae3f4c0c2c10f03c1060685790ad021e42c20a5d1f123ce043c8fe41298a0e430a079c0f32411048ea08870a81bb0ef40a38293010d001e00390e300ea4844091922a800f438c00380dd007201d491540dda1c6001c0a89220817b0324086945c800f060406e8129030a052c086815b000e01240fe935d017907f6086800708de032428981fa829703740a58185a06e3f643098874829704a406e81fd23fe24c40c084a7030a4b6c96792270296456a0fed1ff126204a406e840503fa60d496d92cf22b604f48c341fda59e02f605e921a8253037485e90dd0c260f9c30997dd02b5037687180cf01ba080c0948931030207f2094c0cf01a20fc40c0850f025201d4809801e82534b6c1f385db00ea04a2101c0d1245507f603a901303f7056c00f804907da177c2ed833c81bb033c32880dd00ea47b20f8c1f1021e04ec8a241f1a29a03948a441d583aa420a0f4c08f010243a2081c63f020607a20f7c12d021e420a0f0d20f019e43220d3c1a703c2432408590d683c304cc0919208834f486486d811b24190186387806082fb05f40d3922902d247da07ec1e123ee03f486d41eda2ea03948c141eba292033c83f41c7838e454a0f3d091211a04ec84a40a980e602a20e3d14b01e6451a0b1c1c702c5077e9fe818e82ef077c0bb81df03ce42e407290c483cf077c08d815123c5076e0818212838f076c06381c683b7076c08580df23c9076e0ed91ea83c7059490740ef81e603bc914411d823a47f20edc0ef2409071e0b1811d02ca47820b1c16323d2478c08791f282c7058c90180f32429058e072813b2415001e0b1800681830304003417582ea001a0ddc1bb000d06fea298006836f06dc0034047808e001a02ac055000d054e0a98006837b54bc00341af8f7a001a066c0cd000d0216042800680a30144003401f803e001a019c033000d06ae16b80068353245c003405b80b6001a0d0c1eb000d067644180068337) (ReplayFast.packedGroup 6 0x1748c48033030e06fc0dc80d7265243fc8c586f303fd00ae018800122ea10f484b8035011200ac07390fe806300c4019c00122ea00ec01f8613006645ec085811b230a4c2c84b4033807e00ec00091751d96425c0998032807f00ec00091752312033c0879097286e45ea01dc00122ea00d40b340018002037c019c003230900060198041000211740b34031807600fa000c0010df24622000c4cd02a64624020847b0002425c01880fa800301040b3804108f646242668153088e00048bd40418006461406f803f01d243fc071911b00fe5e0201fd09701ce43fc070911b26be000c044403780061334095810708aa184c01b8156807b4b3c8ba403b807601b49d880e921fd00ee266917b03c2043c22a9188806f0134044403588a6112c8c1803381d6425a015c0451ec23d8c0b8802b039500be03a9184803f023c8c29097007203448ba918900370194044401581ea00d40164005812a008c0029781016e012400a80030049005600a8005824a008c00f8005005e019c13c93330dc2006a017c005097a007c24c800308c205da002c01f08de032409280230256064477e80c1022e00bc9a0800f0066183c43a84bb000a0142019c0c9003e12640c88023024a04ac2378efd0182045c01782792682003c0418025000a225409280230332598c75b4005808e12ec0028035071100be1d4807304864a8c00d401f824a008c0d580bd009200bc999806f00ce3ea400f936b1d6a3d8409e8f3a803f007c0018050805f045c7d48303019603fc00f401b875204941bf80b101320464b918302802b0494011812b01760054b3c802f06fe097c0d08099026217dc307806300b21abc00d9235040e4ef2017c02301760674b3c402bad3e007a014c6df00864ff40c78078804f049409b401d822605fa008d4950022007419880ab0336185c0ba401d834606da00cc00302cd0046335800309ce059ca0980110ef24efc03d864907f61d6a008c3190006059c02780d70ab219ac00c84e70056049402a83c10e1626e405581370022044c01380850316007425e8717058e0904a258029020a07dc10780708053000c05180a1030631c4bb28c38804f013c06b802b078226e408984e70cd61c2c3688003002200640928055005a04dc05583c302ce15642ab87610eb6026c38d94790bda00a41b2824104620334113809707fe009c36680432896060c090803321e202840174033820a0a040b682bb19fd00be06d80e90076449a015c4e7036e0ecc02780d70006059c095866b066a4d34368873103161d6c04d82a9005203341ff802b004a4de49fb94852f5e0652015c3d501220e1402040298006059c335977b097a0f54af54017802e48340f191e6802f03bc08e91f6801b06a4001c12700061dbc03a8029029a003400b802b006602d40a68127002e01d4001876f001a00ac01790d6806700a4001876f23fa00340a680030ede01d40938017005600fc001876f00ea487a017c127010100ae0368122805301d400181270ede00340158185007a00a409380030ede01d4006802b0eda1d9c0a6893101e600bc4988037019e02fc02581d90065012e8dc8f56806f3f4c01b812b12623ad401940379d5e3a0c7458e7f0bd63acc04f8036807b049c001876f00ea0034015814d29b201ac1014033819207ec19f95350296003c005830c805f0324093814d009a3fcca9a85db005e102a014c12700061dbc03a800d0056053401492db009a0324a9a8703015e5044017d36b1e0100ae049870c805301d4001876f024e053401481791e523c9c0808931007a07ea014c00d003201d400187670ede049c0a68029005a00bc019802b1262015c05481fc805301d402d803300520afc74c40339d3604f47a84029824e54d402d800b001e5ec4455814b00ea000c3b3876f029a00a401981a500560c3400f4033824e54d4005800f2f6222ac0a5807500061d9c3b7814d0046016c05f80f5067e0c34015c1e9015a04f40944029824e54d4005800f2f6222ac30c814b29b201d4001876d0ece1dbc0a6817b005e02fc19f850d061a179c0f480ad03e604f485190d3218606d410a8060801b01d4001876d0ede049c006878301a610dc029810901723f5c1a6802900661864985803d028e00ac0b58104807b54d4005800f0c324c2c0a58179017e0c3419f402b80061db47eb8053024e0572014c0030eda00347eb80b90212056402980750ede049c0a68029005600f40ae8076807b012c01e81dc805700ac0ae80a4805701f40a8815d03d500a6001876d001a3f5c05c815900a600d403a80dd22ad0036014809d0056000c03a814d024e0034a9a80b30ede075a015c127029a00a404e800d2a6a02cc001876f0186054401540c38186049c0a68029013a02cc001876f21c1030e093814d0052027400695350166000c3b780b5827600aa059c04b007a091a02dc07500061dbc093802e801b049c0a68fd300ea003c00597ad081650442ed85e50592091c0b788850192213c02d80d90166067c00d800c8167032409381611209027604e80af80ea049c001876f030902b60968138813b00a403a80030ede049c049809c81532f2422082be80af24c474d8e9903f500a603a80030ede049c0a68009002e00a402b921f203a435c0b491f103f624c202bc009007e00ac49881fb1d6a033c820403f82a2))) (q (ReplayFast.packedGroup 4 0x2c0078029002d003e0018009001613340dd400b802a023c007800a802b0054005810d1261003e00480030189002e001801b019200240478155004a005400f8499091a04ac4998197001e002cbd6401f802a006c0478009000600940aa80f08037000c004808f004a24c400ac0090006059c047817d01da001a004c015011e000c0b380810012001c75a810304110056047800300290066003844300da000400c8141276a4ecc8ab80e921f500660038443243201b49d980e92221001e0478003000e00560d381c1002a006400d921f0266438200dc0d1018e435a00cc1a7038200540e190da802b00540a7810701924b3a00ac1670041001e003817d0012000404494d1003204bc0a28015035a3ad40ed8770800f001c1f8801b01f9001e0008019000e05148644007800e12c4044804501ed001e00380198102436a003c1110002007c07e863f0056053c044808b29961d943b5852902e65a7c08a81bd03f205c41978189039a093408f8019038a001a015c12f002a1dac045401f821a50ea000c001230604340009183014e00048c1802f003e46240b280d122ea01e484b401f8002460c015845b003e000403a9182805700048c180750002460c0539097230a00e401e4001800245d40198037006200440009175006200d4266802b0e4e) (q (ReplayFast.packedGroup 3 0x29c00183310026033400c8200800304ac0038009014e0f0400181af0662008c00080050361000609580070012029c1e083c30006049400683310026002c0d780110666008c000822500be023493940018226000400a90fa8017003c00440078016001a009c12500aa009a003c023002e4dec09280132526001a00bc0030026001c0bf8069024a580a00ac087052a051a009c0030046002c477808f0039002e005800f824a0152005c1250016003c001802326f2022a000c1d1000200b2007c00301a9002e005800302fe004c01192f280030484000400badae04d2004c0030012002c007805d0052058a007c0030012) (ReplayFast.packedGroup 1 0x1024a068a000c00101ae013c0044001833e000c003800906660cc40118013024a044c00080052c820222002c0070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38336 : (runProg 6 (evenMask 217) (s38336,get4 s38336 0) p38336).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h42 h64 h72 h76 h80 h84 h103 h106 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38336 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,Z6594,(R u1 Z3 1)⟩,⟨(R u24 Z995 24),Z4467,(R (R Z7765 u64 64) u128 128),(R u24 Z995 24)⟩,⟨Z1799,(R (R (R Z5320 u42 42) u84 84) u106 106),Z1799,Z1799⟩,⟨(R u49 Z2526 49),Z5742,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3771,Z6755,(R u12 (R u8 Z159 8) 12)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z4654 u42 42) u106 106),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1940,(R Z5413 u84 84),Z1940,Z1940⟩,⟨Z2742,Z5966,Z2742,Z2742⟩⟩,⟨⟨Z455,Z4176,(R (R Z6958 u64 64) u128 128),Z455⟩,⟨Z1394,Z5106,Z1394,Z1394⟩,⟨Z2197,Z5515,Z2197,Z2197⟩,⟨Z2878,Z6142,Z2878,Z2878⟩⟩,⟨⟨Z742,Z4314,Z7372,Z742⟩,⟨(R u93 Z1529 93),Z5220,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2359 109),Z5619,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6400 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,Z6630,(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),Z4516,(R (R Z7811 u64 64) u128 128),(R u29 Z1044 29)⟩,⟨Z1828,(R Z5341 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z5777,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3830,Z6807,(R u8 Z262 8)⟩,⟨Z1254,Z4687,Z1254,Z1254⟩,⟨Z1974,Z5437,Z1974,Z1974⟩,⟨Z2774,Z6006,Z2774,Z2774⟩⟩,⟨⟨(R u12 Z519 12),Z4212,(R (R Z7106 u64 64) u128 128),(R u12 Z519 12)⟩,⟨(R u12 Z1419 12),Z5136,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2232,Z5536,Z2232,Z2232⟩,⟨Z2946,Z6192,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4350,(R (R Z7538 u64 64) u128 128),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1567 29),Z5242,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5648,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3207 u128 128),Z6440,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3665,(R (R Z6670 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1128,Z4556,Z1128,Z1128⟩,⟨Z1850,(R Z5363 u84 84),Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z5806,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z3874,(R (R Z6847 u64 64) u128 128),Z300⟩,⟨Z1330,Z4731,Z1330,Z1330⟩,⟨(R u103 Z2024 103),Z5460,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2802,Z6038,Z2802,Z2802⟩⟩,⟨⟨(R u12 Z569 12),Z4246,Z7242,(R u12 Z569 12)⟩,⟨(R u29 Z1475 29),(R (R Z5172 u42 42) u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 Z2285 124),Z5558,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3018,Z6242,Z3018,Z3018⟩⟩,⟨⟨Z907,Z4381,(R (R Z7617 u64 64) u128 128),Z907⟩,⟨(R u80 Z1638 80),Z5263,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2472,Z5676,Z2472,Z2472⟩,⟨Z3327,Z6524,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,Z6715,(R u1 Z102 1)⟩,⟨Z1160,Z4599,Z1160,Z1160⟩,⟨Z1866,(R Z5384 u84 84),Z1866,Z1866⟩,⟨(R u124 Z2659 124),Z5853,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u8 Z360 8),Z4130,(R (R Z6873 u64 64) u128 128),(R u8 Z360 8)⟩,⟨Z1356,(R Z5082 u84 84),Z1356,Z1356⟩,⟨(R u103 Z2058 103),(R (R Z5492 u42 42) u106 106),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2832 103),Z6086,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4274 u84 84),Z7318,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),(R Z5199 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z5589,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3082 124),(R (R Z6290 u64 64) u128 128),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z960,Z4415,Z7733,Z960⟩,⟨Z1750,(R (R Z5297 u42 42) u106 106),Z1750,Z1750⟩,⟨(R u113 Z2509 113),(R (R Z5710 u42 42) u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3458,Z6562,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,Z6602,(R u1 Z18 1)⟩,⟨Z999,Z4480,(R (R Z7775 u64 64) u128 128),Z999⟩,⟨Z1811,(R Z5326 u84 84),Z1811,Z1811⟩,⟨(R u49 Z2530 49),Z5752,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3794,Z6765,(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R (R Z4659 u42 42) u106 106),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1948,Z5419,Z1948,Z1948⟩,⟨Z2750,Z5978,Z2750,Z2750⟩⟩,⟨⟨Z476,Z4188,(R (R Z7000 u64 64) u128 128),Z476⟩,⟨Z1403,Z5113,Z1403,Z1403⟩,⟨Z2211,Z5520,Z2211,Z2211⟩,⟨(R (R Z2890 u88 88) u128 128),Z6150,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4326,(R (R Z7387 u64 64) u128 128),(R Z748 u16 16)⟩,⟨(R u93 Z1533 93),Z5225,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2381 u106 106),Z5624,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6412,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z6638,Z35⟩,⟨(R u93 Z1077 93),(R (R Z4528 u42 42) u106 106),(R (R Z7822 u64 64) u128 128),(R u93 Z1077 93)⟩,⟨Z1832,(R Z5346 u84 84),Z1832,Z1832⟩,⟨(R u49 Z2577 49),Z5782,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z282,Z3847,(R (R Z6817 u64 64) u128 128),Z282⟩,⟨(R u93 Z1287 93),Z4692,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2006 103),Z5442,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2778,Z6014,Z2778,Z2778⟩⟩,⟨⟨Z551,Z4219,(R (R Z7136 u64 64) u128 128),Z551⟩,⟨(R u12 Z1427 12),Z5142,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2238,Z5542,Z2238,Z2238⟩,⟨(R (R Z2969 u42 42) u60 60),Z6204,(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4362,Z7554,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1581 93),Z5247,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5656 u42 42) u106 106),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3234 u64 64),Z6496,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3679,Z6678,(R u65 Z68 65)⟩,⟨(R Z1142 u88 88),Z4566,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1854,(R Z5368 u84 84),Z1854,Z1854⟩,⟨(R u113 Z2615 113),Z5813,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z340,Z3879,(R (R Z6855 u64 64) u128 128),Z340⟩,⟨Z1341,Z5064,Z1341,Z1341⟩,⟨(R u103 Z2028 103),Z5468,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2815,Z6058,Z2815,Z2815⟩⟩,⟨⟨(R u12 Z579 12),Z4251,Z7251,(R u12 Z579 12)⟩,⟨(R u93 Z1485 93),(R (R Z5177 u42 42) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2301 45),(R (R Z5570 u42 42) u106 106),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3029 124),Z6254,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z928,(R (R Z4393 u42 42) u106 106),(R (R Z7631 u64 64) u128 128),Z928⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5271,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2482 u128 128),(R (R Z5689 u42 42) u106 106),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3337,Z6536,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,(R (R Z6730 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1193,Z4605,Z1193,Z1193⟩,⟨Z1870,(R (R (R Z5397 u42 42) u84 84) u106 106),Z1870,Z1870⟩,⟨(R u124 Z2668 124),Z5862,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4136,(R (R Z6883 u64 64) u128 128),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1360,Z5089,Z1360,Z1360⟩,⟨(R u103 Z2064 103),Z5497,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2841,(R (R Z6098 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4286 u42 42) u84 84) u106 106),(R (R Z7331 u64 64) u128 128),(R Z692 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5204 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z5596,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3092 124),Z6362,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z981,Z4422,Z7741,Z981⟩,⟨(R Z1760 u106 106),Z5302,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2513 113),Z5720,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3465,(R (R Z6567 u64 64) u128 128),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,Z6610,(R u65 Z22 65)⟩,⟨Z1003,Z4490,(R (R Z7790 u64 64) u128 128),Z1003⟩,⟨Z1820,(R Z5330 u84 84),Z1820,Z1820⟩,⟨(R u113 Z2550 113),Z5757,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3813,Z6771,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z4668 u42 42) u106 106),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1963,Z5425,Z1963,Z1963⟩,⟨Z2763,Z5990,Z2763,Z2763⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4195,(R (R Z7021 u64 64) u128 128),(R (R Z507 u76 76) u106 106)⟩,⟨Z1409,(R (R Z5120 u42 42) u106 106),Z1409,Z1409⟩,⟨Z2219,Z5526,Z2219,Z2219⟩,⟨(R u49 Z2907 49),Z6160,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 Z757 80),Z4334,Z7490,(R u80 Z757 80)⟩,⟨Z1553,Z5230,Z1553,Z1553⟩,⟨(R u45 Z2386 45),(R (R Z5636 u42 42) u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3179 u64 64),Z6422,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R (R Z6651 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1095,Z4536,(R (R Z7842 u64 64) u128 128),Z1095⟩,⟨Z1836,(R Z5351 u84 84),Z1836,Z1836⟩,⟨(R u49 Z2587 49),(R (R Z5796 u42 42) u106 106),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z292,Z3853,Z6833,Z292⟩,⟨Z1304,Z4706,Z1304,Z1304⟩,⟨(R u103 Z2010 103),Z5448,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2782,Z6022,Z2782,Z2782⟩⟩,⟨⟨Z558,(R (R Z4228 u42 42) u106 106),(R (R Z7169 u64 64) u128 128),Z558⟩,⟨(R u124 Z1446 124),Z5151,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2242,Z5547,Z2242,Z2242⟩,⟨(R u124 Z2976 124),Z6214,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4368,Z7582,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1591 93),Z5252,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2456 u64 64),Z5661,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3259 u128 128),Z6506,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3699,Z6696,Z87⟩,⟨Z1146,Z4583,Z1146,Z1146⟩,⟨Z1858,(R Z5373 u84 84),Z1858,Z1858⟩,⟨Z2628,(R (R Z5841 u42 42) u106 106),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z344 103),Z3883,Z6859,(R u103 Z344 103)⟩,⟨Z1346,Z5071,Z1346,Z1346⟩,⟨Z2044,Z5475,Z2044,Z2044⟩,⟨(R u103 Z2819 103),Z6070,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4258 u84 84),Z7265,(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1489 93),Z5185,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z5575,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3033 124),Z6264,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z932 u84 84),Z4398,(R (R Z7696 u64 64) u128 128),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5279,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2497 49),Z5694,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3395,Z6544,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,Z6740,(R u65 Z126 65)⟩,⟨(R Z1197 u88 88),Z4615,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z1905 109),(R (R (R Z5402 u42 42) u84 84) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z5871,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4155,Z6901,(R u1 Z420 1)⟩,⟨Z1380,Z5093,Z1380,Z1380⟩,⟨Z2073,Z5502,Z2073,Z2073⟩,⟨(R u24 Z2847 24),Z6106,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4294 u84 84),Z7354,(R u80 Z708 80)⟩,⟨(R u29 Z1505 29),Z5209,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),Z5603,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6374,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R Z985 u84 84),Z4434,(R (R Z7747 u64 64) u128 128),(R Z985 u84 84)⟩,⟨Z1765,Z5309,Z1765,Z1765⟩,⟨(R u113 Z2517 113),(R (R Z5732 u42 42) u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3491,Z6573,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,Z6620,(R u65 Z26 65)⟩,⟨(R u24 Z1007 24),Z4508,(R (R Z7802 u64 64) u128 128),(R u24 Z1007 24)⟩,⟨Z1824,(R Z5336 u84 84),Z1824,Z1824⟩,⟨(R u113 Z2554 113),(R (R Z5770 u42 42) u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3821,Z6793,(R u65 Z232 65)⟩,⟨(R u24 Z1219 24),Z4675,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z1969,Z5430,Z1969,Z1969⟩,⟨Z2770,Z5998,Z2770,Z2770⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4200,Z7055,(R (R Z511 u76 76) u106 106)⟩,⟨Z1413,Z5125,Z1413,Z1413⟩,⟨Z2224,Z5531,Z2224,Z2224⟩,⟨(R u113 Z2933 113),Z6180,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4344 u42 42) u106 106),(R (R Z7500 u64 64) u128 128),(R u80 Z807 80)⟩,⟨(R u29 Z1557 29),Z5237,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2409 109),Z5641,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3183,Z6430,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,Z6658,(R u1 Z44 1)⟩,⟨(R u24 Z1108 24),Z4546,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1845,(R (R (R Z5356 u42 42) u84 84) u106 106),Z1845,Z1845⟩,⟨(R u49 Z2591 49),(R (R Z5801 u42 42) u106 106),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3861,Z6841,(R Z296 u72 72)⟩,⟨Z1323,Z4718,Z1323,Z1323⟩,⟨(R u103 Z2016 103),Z5455,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2786,Z6030,Z2786,Z2786⟩⟩,⟨⟨(R Z562 u76 76),Z4234,Z7216,(R Z562 u76 76)⟩,⟨(R u29 Z1469 29),Z5160,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2260 12),Z5553,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2997 u106 106),Z6228,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4376,(R (R Z7604 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1595 93),Z5257,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5667,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3317,Z6514,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R (R Z6710 u64 64) u128 128),(R u1 Z92 1)⟩,⟨(R u24 Z1151 24),(R (R Z4593 u42 42) u106 106),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1862,(R Z5378 u84 84),Z1862,Z1862⟩,⟨Z2651,(R (R Z5846 u42 42) u106 106),Z2651,Z2651⟩⟩,⟨⟨(R u8 Z354 8),Z4123,Z6863,(R u8 Z354 8)⟩,⟨Z1350,(R Z5075 u84 84),Z1350,Z1350⟩,⟨(R u8 Z2049 8),Z5480,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u103 Z2823 103),Z6078,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4266 u84 84),(R (R Z7277 u64 64) u128 128),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1493 93),(R Z5194 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z5582,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3044,Z6274,Z3044,Z3044⟩⟩,⟨⟨Z941,Z4406,(R (R Z7717 u64 64) u128 128),Z941⟩,⟨(R Z1733 u42 42),(R (R Z5292 u42 42) u106 106),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2505 49),Z5701,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3452,Z6552,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,Z6750,(R u65 Z130 65)⟩,⟨(R u24 Z1203 24),Z4620,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z1917 109),(R Z5407 u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2720 113),Z5958,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4164 u42 42) u106 106),Z6910,(R u65 Z441 65)⟩,⟨Z1384,Z5100,Z1384,Z1384⟩,⟨(R u109 Z2122 109),Z5509,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2859 24),Z6130,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u80 Z713 80),(R Z4308 u84 84),Z7364,(R u80 Z713 80)⟩,⟨(R u29 Z1509 29),(R (R Z5215 u42 42) u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2338 45),Z5613,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6384,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z991,Z4446,Z7754,Z991⟩,⟨(R Z1791 u39 39),(R Z5315 u84 84),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2522,(R (R Z5737 u42 42) u106 106),Z2522,Z2522⟩,⟨Z3498,Z6582,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,(R (R Z6598 u64 64) u128 128),(R u1 Z6 1)⟩,⟨(R u24 Z996 24),Z4474,Z7769,(R u24 Z996 24)⟩,⟨Z1800,(R Z5321 u84 84),Z1800,Z1800⟩,⟨(R u49 Z2527 49),Z5743,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z160 8),Z3773,Z6756,(R u8 Z160 8)⟩,⟨(R u24 Z1208 24),(R (R Z4655 u42 42) u106 106),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1943,(R Z5414 u84 84),Z1943,Z1943⟩,⟨Z2743,Z5968,Z2743,Z2743⟩⟩,⟨⟨Z459,Z4183,(R (R Z6970 u64 64) u128 128),Z459⟩,⟨Z1395,(R (R Z5108 u42 42) u106 106),Z1395,Z1395⟩,⟨Z2198,Z5516,Z2198,Z2198⟩,⟨(R Z2887 u128 128),Z6144,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z745 u16 16),Z4316,(R (R Z7376 u64 64) u128 128),(R Z745 u16 16)⟩,⟨(R u93 Z1530 93),Z5221,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),Z5620,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6406,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,Z6632,(R u65 Z31 65)⟩,⟨Z1065,Z4520,(R (R Z7816 u64 64) u128 128),Z1065⟩,⟨Z1829,(R Z5342 u84 84),Z1829,Z1829⟩,⟨Z2574,Z5778,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z263 8),Z3842,Z6810,(R u8 Z263 8)⟩,⟨(R u29 Z1255 29),Z4688,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,Z5438,Z1975,Z1975⟩,⟨Z2775,Z6008,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z522 12),Z4215,Z7120,(R u12 Z522 12)⟩,⟨(R u12 Z1421 12),Z5137,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2235,Z5537,Z2235,Z2235⟩,⟨Z2953,Z6194,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4352,(R (R Z7545 u64 64) u128 128),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1568 29),Z5243,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2420 109),Z5649,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3208 u128 128),Z6444,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R (R Z6672 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1131,(R (R Z4562 u42 42) u106 106),Z1131,Z1131⟩,⟨Z1851,(R Z5364 u84 84),Z1851,Z1851⟩,⟨(R u113 Z2612 113),Z5809,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3875,Z6848,(R u8 Z302 8)⟩,⟨Z1335,Z4732,Z1335,Z1335⟩,⟨(R u103 Z2025 103),Z5463,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2805,Z6046,Z2805,Z2805⟩⟩,⟨⟨(R u12 Z573 12),Z4247,(R (R Z7247 u64 64) u128 128),(R u12 Z573 12)⟩,⟨(R u29 Z1476 29),(R (R Z5173 u42 42) u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z5566 u42 42) u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3023 u60 60),Z6244,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z908,Z4384,Z7620,Z908⟩,⟨(R u80 Z1644 80),Z5264,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2474 80),Z5678,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3328,Z6528,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,Z6720,(R u1 Z103 1)⟩,⟨Z1161,Z4600,Z1161,Z1161⟩,⟨Z1867,(R Z5386 u84 84),Z1867,Z1867⟩,⟨Z2660,Z5856,Z2660,Z2660⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4132,(R (R Z6877 u64 64) u128 128),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1357,(R Z5083 u84 84),Z1357,Z1357⟩,⟨(R u103 Z2059 103),(R (R Z5493 u42 42) u106 106),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2833 103),Z6088,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4276 u84 84),(R (R Z7319 u64 64) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),(R (R (R Z5201 u42 42) u84 84) u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),(R (R Z5591 u42 42) u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3086 124),(R (R Z6292 u64 64) u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z962,Z4416,Z7734,Z962⟩,⟨Z1751,Z5298,Z1751,Z1751⟩,⟨(R u113 Z2510 113),Z5713,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3460,Z6564,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,Z6604,(R u65 Z19 65)⟩,⟨(R u24 Z1000 24),(R (R Z4486 u42 42) u106 106),Z7776,(R u24 Z1000 24)⟩,⟨Z1815,(R Z5327 u84 84),Z1815,Z1815⟩,⟨(R u49 Z2531 49),(R (R Z5754 u42 42) u106 106),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3799,Z6768,(R (R Z190 u72 72) u84 84)⟩,⟨(R u24 Z1212 24),(R (R Z4660 u42 42) u106 106),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1951,Z5420,Z1951,Z1951⟩,⟨Z2754,Z5980,Z2754,Z2754⟩⟩,⟨⟨Z491,(R Z4190 u84 84),Z7009,Z491⟩,⟨Z1406,Z5114,Z1406,Z1406⟩,⟨Z2212,Z5521,Z2212,Z2212⟩,⟨(R (R Z2891 u88 88) u128 128),Z6152,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z750,Z4328,(R (R Z7391 u64 64) u128 128),Z750⟩,⟨(R u93 Z1534 93),Z5226,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2382,(R (R Z5632 u42 42) u106 106),Z2382,Z2382⟩,⟨Z3158,Z6414,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z6644,(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),Z4531,(R (R Z7826 u64 64) u128 128),(R u93 Z1082 93)⟩,⟨Z1833,(R Z5347 u84 84),Z1833,Z1833⟩,⟨(R u49 Z2578 49),Z5784,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z283,Z3848,Z6829,Z283⟩,⟨(R u93 Z1292 93),Z4694,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2007 103),Z5443,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2779,Z6016,Z2779,Z2779⟩⟩,⟨⟨Z555,Z4220,Z7145,Z555⟩,⟨(R u12 Z1430 12),Z5143,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2239,(R (R Z5544 u42 42) u106 106),Z2239,Z2239⟩,⟨(R (R Z2970 u42 42) u60 60),Z6208,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4364,(R (R Z7556 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1582 93),Z5248,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2424 109),Z5657,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3235 u64 64),Z6498,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,Z6680,(R u65 Z69 65)⟩,⟨(R Z1143 u88 88),Z4568,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1855,(R Z5369 u84 84),Z1855,Z1855⟩,⟨(R u113 Z2616 113),Z5816,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3880,Z6856,(R u103 Z341 103)⟩,⟨Z1343,(R (R Z5066 u42 42) u106 106),Z1343,Z1343⟩,⟨(R u103 Z2029 103),Z5471,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2816 103),Z6062,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z580 12),Z4252,Z7257,(R u12 Z580 12)⟩,⟨(R u93 Z1486 93),Z5179,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2303 45),(R (R Z5571 u42 42) u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3030 124),Z6256,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z929,(R (R Z4394 u42 42) u106 106),Z7688,Z929⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5273,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z5691 u42 42) u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3339,Z6538,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,Z6731,(R u65 Z117 65)⟩,⟨Z1194,Z4607,Z1194,Z1194⟩,⟨Z1871,(R (R (R Z5398 u42 42) u84 84) u106 106),Z1871,Z1871⟩,⟨(R u124 Z2671 124),Z5864,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4144,Z6893,(R u24 (R u8 Z372 8) 24)⟩,⟨Z1368,Z5090,Z1368,Z1368⟩,⟨Z2067,Z5498,Z2067,Z2067⟩,⟨Z2843,(R (R Z6100 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4287 u42 42) u84 84) u106 106),Z7344,(R Z693 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5206 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),Z5597,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3093 124),Z6364,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z982,Z4426,Z7742,Z982⟩,⟨Z1761,Z5305,Z1761,Z1761⟩,⟨(R u113 Z2514 113),Z5721,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3467,(R (R Z6568 u64 64) u128 128),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,Z6612,(R u65 Z23 65)⟩,⟨Z1004,Z4494,(R (R Z7795 u64 64) u128 128),Z1004⟩,⟨Z1821,(R (R (R Z5333 u42 42) u84 84) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z5760,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3816,Z6772,(R u1 Z195 1)⟩,⟨(R u24 Z1216 24),(R (R Z4670 u42 42) u106 106),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1964,Z5426,Z1964,Z1964⟩,⟨Z2764,Z5992,Z2764,Z2764⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4196,(R (R Z7026 u64 64) u128 128),(R (R Z508 u76 76) u106 106)⟩,⟨Z1410,Z5121,Z1410,Z1410⟩,⟨Z2220,Z5527,Z2220,Z2220⟩,⟨(R u113 Z2921 113),(R (R Z6166 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z758 80),Z4336,Z7494,(R u80 Z758 80)⟩,⟨(R u29 Z1554 29),Z5231,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),(R (R Z5637 u42 42) u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3180 u64 64),Z6424,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R (R Z6652 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u24 Z1096 24),Z4538,(R (R Z7847 u64 64) u128 128),(R u24 Z1096 24)⟩,⟨Z1837,(R Z5352 u84 84),Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R (R Z5797 u42 42) u106 106),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z293,Z3854,(R (R Z6838 u64 64) u128 128),Z293⟩,⟨Z1307,Z4714,Z1307,Z1307⟩,⟨(R u103 Z2011 103),Z5449,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2783,Z6024,Z2783,Z2783⟩⟩,⟨⟨(R Z559 u76 76),Z4230,Z7178,(R Z559 u76 76)⟩,⟨(R u124 Z1452 124),Z5156,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2247,Z5549,Z2247,Z2247⟩,⟨(R u124 Z2983 124),Z6216,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4369,(R (R Z7587 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1592 93),Z5253,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2457 u16 16),Z5662,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3260 u128 128),Z6508,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3703,(R (R Z6700 u64 64) u128 128),Z88⟩,⟨(R Z1147 u88 88),Z4584,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1859,(R (R (R Z5375 u42 42) u84 84) u106 106),Z1859,Z1859⟩,⟨Z2647,(R (R Z5842 u42 42) u106 106),Z2647,Z2647⟩⟩,⟨⟨(R u103 Z345 103),Z3885,Z6860,(R u103 Z345 103)⟩,⟨Z1347,Z5072,Z1347,Z1347⟩,⟨(R u8 Z2045 8),Z5476,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2820,Z6072,Z2820,Z2820⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4260 u84 84),Z7266,(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1490 93),Z5188,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z5576,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3034 124),Z6268,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z933 u84 84),Z4399,(R (R Z7704 u64 64) u128 128),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5281,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2499 49),Z5696,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3433,Z6546,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,Z6741,(R u65 Z127 65)⟩,⟨(R Z1198 u88 88),Z4616,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5403 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),(R (R Z5950 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4156,Z6903,(R u1 Z421 1)⟩,⟨Z1381,(R (R Z5095 u42 42) u106 106),Z1381,Z1381⟩,⟨(R Z2082 u72 72),Z5504,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2852,Z6114,Z2852,Z2852⟩⟩,⟨⟨(R u80 Z709 80),(R Z4296 u84 84),Z7356,(R u80 Z709 80)⟩,⟨(R u29 Z1506 29),Z5210,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2332 45),Z5604,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6378,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4442 u42 42) u106 106),Z7748,(R Z986 u84 84)⟩,⟨(R Z1786 u39 39),Z5312,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2518 113),(R (R Z5733 u42 42) u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3493,Z6574,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,Z6624,(R u65 Z27 65)⟩,⟨(R u24 Z1008 24),Z4510,Z7803,(R u24 Z1008 24)⟩,⟨Z1825,(R Z5338 u84 84),Z1825,Z1825⟩,⟨(R u113 Z2555 113),(R (R Z5772 u42 42) u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,Z3823,Z6795,Z244⟩,⟨(R u24 (R u8 Z1220 8) 24),Z4679,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z1971,Z5433,Z1971,Z1971⟩,⟨Z2771,Z6000,Z2771,Z2771⟩⟩,⟨⟨Z512,Z4202,(R (R Z7067 u64 64) u128 128),Z512⟩,⟨Z1414,Z5129,Z1414,Z1414⟩,⟨Z2225,Z5532,Z2225,Z2225⟩,⟨(R u113 Z2934 113),Z6182,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z813 80),Z4346,Z7516,(R u80 Z813 80)⟩,⟨(R u29 Z1564 29),Z5238,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5642,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3202,Z6432,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,Z6660,(R u1 Z45 1)⟩,⟨(R u24 Z1111 24),Z4547,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1846,(R Z5357 u84 84),Z1846,Z1846⟩,⟨(R u113 Z2602 113),Z5802,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3866,Z6842,(R Z297 u72 72)⟩,⟨Z1327,Z4719,Z1327,Z1327⟩,⟨(R u103 Z2021 103),(R (R Z5457 u42 42) u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2787,Z6031,Z2787,Z2787⟩⟩,⟨⟨(R Z563 u76 76),Z4235,Z7221,(R Z563 u76 76)⟩,⟨(R u29 Z1471 29),Z5161,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2273,Z5554,Z2273,Z2273⟩,⟨Z2999,(R (R Z6230 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z883,Z4378,Z7606,Z883⟩,⟨Z1606,Z5259,Z1606,Z1606⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z5673 u42 42) u106 106),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3318,Z6516,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3721,(R (R Z6712 u64 64) u128 128),(R u1 Z99 1)⟩,⟨(R u24 Z1154 24),(R (R Z4594 u42 42) u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1863,(R Z5380 u84 84),Z1863,Z1863⟩,⟨(R Z2652 u60 60),(R (R Z5848 u42 42) u106 106),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4124,(R (R Z6868 u64 64) u128 128),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1353,(R Z5076 u84 84),Z1353,Z1353⟩,⟨(R u8 Z2050 8),(R (R Z5488 u42 42) u106 106),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u103 Z2827 103),Z6080,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4268 u84 84),Z7278,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),(R Z5195 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),Z5583,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3051,Z6276,Z3051,Z3051⟩⟩,⟨⟨Z957,Z4407,(R (R Z7726 u64 64) u128 128),Z957⟩,⟨Z1735,(R (R Z5293 u42 42) u106 106),Z1735,Z1735⟩,⟨(R u113 Z2506 113),Z5703,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3454,Z6554,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z139,Z3765,Z6751,Z139⟩,⟨(R u24 (R u8 Z1204 8) 24),(R (R Z4650 u42 42) u106 106),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1924,(R Z5408 u84 84),Z1924,Z1924⟩,⟨Z2731,Z5960,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z446 65),Z4168,(R (R Z6916 u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1385,Z5101,Z1385,Z1385⟩,⟨(R u109 Z2128 109),Z5511,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2867,Z6132,Z2867,Z2867⟩⟩,⟨⟨Z722,(R Z4310 u84 84),(R (R Z7369 u64 64) u128 128),Z722⟩,⟨(R u29 Z1510 29),Z5216,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2339 45),Z5615,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6386,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z992,Z4456,Z7757,Z992⟩,⟨(R u103 Z1796 103),(R Z5316 u84 84),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2523 49),Z5738,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3500,Z6584,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3547,(R (R Z6599 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z997,Z4476,Z7770,Z997⟩,⟨(R u103 Z1808 103),(R Z5322 u84 84),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2528 49),Z5745,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u12 Z161 12),Z3774,Z6758,(R u12 Z161 12)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R (R Z4656 u42 42) u106 106),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1945,(R Z5417 u84 84),Z1945,Z1945⟩,⟨Z2748,Z5974,Z2748,Z2748⟩⟩,⟨⟨Z465,Z4184,Z6984,Z465⟩,⟨Z1400,Z5109,Z1400,Z1400⟩,⟨Z2199,Z5517,Z2199,Z2199⟩,⟨(R (R Z2888 u88 88) u128 128),Z6146,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4318,(R (R Z7382 u64 64) u128 128),(R Z746 u16 16)⟩,⟨(R u93 Z1531 93),Z5223,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),Z5621,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6408,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z6634,(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),(R (R Z4526 u42 42) u106 106),(R (R Z7817 u64 64) u128 128),(R u93 Z1070 93)⟩,⟨Z1830,(R Z5343 u84 84),Z1830,Z1830⟩,⟨Z2575,Z5779,Z2575,Z2575⟩⟩,⟨⟨Z267,Z3843,Z6811,Z267⟩,⟨(R u93 Z1281 93),Z4690,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1976,Z5439,Z1976,Z1976⟩,⟨Z2776,Z6010,Z2776,Z2776⟩⟩,⟨⟨Z531,Z4216,(R (R Z7127 u64 64) u128 128),Z531⟩,⟨Z1424,Z5139,Z1424,Z1424⟩,⟨Z2236,Z5538,Z2236,Z2236⟩,⟨Z2964,Z6196,Z2964,Z2964⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4354,Z7546,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1569 29),Z5245,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2421 109),Z5652,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3209,(R (R Z6448 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,Z6674,(R u65 Z66 65)⟩,⟨Z1139,(R (R Z4563 u42 42) u106 106),Z1139,Z1139⟩,⟨Z1852,(R (R (R Z5366 u42 42) u84 84) u106 106),Z1852,Z1852⟩,⟨(R u113 Z2613 113),Z5810,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3877,Z6849,(R u8 Z308 8)⟩,⟨Z1336,Z5058,Z1336,Z1336⟩,⟨(R u103 Z2026 103),Z5464,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2809,Z6050,Z2809,Z2809⟩⟩,⟨⟨(R u12 Z574 12),Z4248,Z7248,(R u12 Z574 12)⟩,⟨(R u29 Z1483 29),(R (R Z5174 u42 42) u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),(R (R Z5567 u42 42) u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3026 124),Z6250,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z926,Z4386,(R (R Z7626 u64 64) u128 128),Z926⟩,⟨(R (R Z1654 u88 88) u128 128),Z5268,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u80 Z2476 80),Z5679,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3331,(R (R Z6532 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3738,Z6723,(R u1 Z104 1)⟩,⟨Z1167,Z4602,Z1167,Z1167⟩,⟨Z1868,(R Z5388 u84 84),Z1868,Z1868⟩,⟨(R u124 Z2662 124),Z5858,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4134,(R (R Z6880 u64 64) u128 128),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1358,(R Z5087 u84 84),Z1358,Z1358⟩,⟨(R u103 Z2061 103),Z5494,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2835,Z6090,Z2835,Z2835⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4278 u84 84),Z7326,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),(R Z5202 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),Z5593,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3087 124),Z6350,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z979,Z4419,Z7735,Z979⟩,⟨Z1757,Z5299,Z1757,Z1757⟩,⟨(R u113 Z2511 113),(R (R Z5718 u42 42) u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3462,(R (R Z6565 u64 64) u128 128),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,Z6606,(R u65 Z20 65)⟩,⟨(R u24 Z1001 24),(R (R Z4487 u42 42) u106 106),(R (R Z7781 u64 64) u128 128),(R u24 Z1001 24)⟩,⟨Z1818,(R Z5328 u84 84),Z1818,Z1818⟩,⟨(R u49 Z2532 49),Z5755,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3800,Z6769,(R (R Z191 u76 76) u84 84)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z4666 u42 42) u106 106),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1956,Z5422,Z1956,Z1956⟩,⟨Z2757,Z5986,Z2757,Z2757⟩⟩,⟨⟨Z502,(R Z4192 u84 84),Z7011,Z502⟩,⟨Z1407,Z5115,Z1407,Z1407⟩,⟨Z2215,Z5523,Z2215,Z2215⟩,⟨(R (R Z2892 u88 88) u128 128),Z6154,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z755 80),Z4332,(R (R Z7394 u64 64) u128 128),(R u80 Z755 80)⟩,⟨(R u93 Z1535 93),(R (R Z5228 u42 42) u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2383 45),(R (R Z5633 u42 42) u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3175,Z6418,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,Z6648,(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),Z4534,(R (R Z7831 u64 64) u128 128),(R u93 Z1083 93)⟩,⟨Z1834,(R Z5348 u84 84),Z1834,Z1834⟩,⟨(R u49 Z2579 49),Z5785,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z290,Z3849,Z6830,Z290⟩,⟨(R u93 Z1293 93),Z4696,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2008 103),Z5445,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2780,Z6018,Z2780,Z2780⟩⟩,⟨⟨Z556,(R (R Z4226 u42 42) u106 106),(R (R Z7151 u64 64) u128 128),Z556⟩,⟨Z1440,Z5148,Z1440,Z1440⟩,⟨Z2240,Z5545,Z2240,Z2240⟩,⟨(R (R Z2972 u42 42) u60 60),Z6210,(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4366,(R (R Z7560 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1583 93),Z5249,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2435,Z5658,Z2435,Z2435⟩,⟨Z3237,Z6502,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R (R Z6688 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R Z1144 u88 88),Z4575,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1856,(R Z5371 u84 84),Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R (R Z5838 u42 42) u106 106),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3881,Z6857,(R u103 Z342 103)⟩,⟨Z1344,Z5067,Z1344,Z1344⟩,⟨Z2030,Z5472,Z2030,Z2030⟩,⟨Z2817,Z6064,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z581 12),(R Z4254 u84 84),Z7259,(R u12 Z581 12)⟩,⟨(R u93 Z1487 93),Z5181,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2306 45),Z5572,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3031 124),Z6260,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4395 u42 42) u106 106),Z7689,(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5275,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2492 49),(R (R Z5692 u42 42) u106 106),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3341,Z6540,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,Z6735,(R u65 Z118 65)⟩,⟨(R Z1195 u88 88),Z4608,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1894 u39 39),(R (R (R Z5399 u42 42) u84 84) u106 106),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2677 u84 84),Z5865,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4151,Z6894,(R (R u8 Z375 8) u16 16)⟩,⟨Z1369,Z5091,Z1369,Z1369⟩,⟨Z2068,Z5499,Z2068,Z2068⟩,⟨(R u24 Z2844 24),Z6102,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4288 u42 42) u84 84) u106 106),Z7345,(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5207 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2328 109),Z5599,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3094 124),Z6366,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z983 u84 84),Z4430,Z7743,(R Z983 u84 84)⟩,⟨(R Z1762 u106 106),Z5306,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2515 113),Z5723,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3488,Z6570,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,Z6614,(R u65 Z24 65)⟩,⟨Z1005,Z4500,Z7797,Z1005⟩,⟨Z1822,(R Z5334 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2552 113),(R (R Z5768 u42 42) u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3818,Z6773,(R u65 Z221 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R Z4671 u42 42) u106 106),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1966,Z5427,Z1966,Z1966⟩,⟨Z2768,Z5994,Z2768,Z2768⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4198,(R (R Z7030 u64 64) u128 128),(R (R Z509 u76 76) u106 106)⟩,⟨Z1411,Z5122,Z1411,Z1411⟩,⟨Z2222,Z5528,Z2222,Z2222⟩,⟨(R u113 Z2927 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z776,(R (R Z4342 u42 42) u106 106),Z7495,Z776⟩,⟨(R u29 Z1555 29),Z5233,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z5638,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3181 u64 64),Z6426,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,Z6654,(R u1 Z42 1)⟩,⟨(R u24 Z1099 24),Z4539,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1838,(R Z5353 u84 84),Z1838,Z1838⟩,⟨(R u49 Z2589 49),(R (R Z5798 u42 42) u106 106),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3855,Z6839,(R Z294 u72 72)⟩,⟨Z1321,Z4715,Z1321,Z1321⟩,⟨(R u103 Z2013 103),Z5452,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2784,(R (R Z6026 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R Z560 u76 76),Z4231,Z7180,(R Z560 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5158 u42 42) u106 106),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u12 Z2249 12),Z5550,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 Z2985 124),Z6218,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4370,(R (R Z7596 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1593 93),Z5254,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5665 u42 42) u106 106),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3261 u128 128),Z6510,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R (R Z6706 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1148,Z4587,Z1148,Z1148⟩,⟨Z1860,(R Z5376 u84 84),Z1860,Z1860⟩,⟨(R Z2649 u60 60),(R (R Z5843 u42 42) u106 106),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u103 Z346 103),Z3886,Z6861,(R u103 Z346 103)⟩,⟨Z1348,(R Z5073 u84 84),Z1348,Z1348⟩,⟨(R u8 Z2046 8),Z5477,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u103 Z2821 103),Z6074,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4262 u84 84),Z7267,(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1491 93),Z5189,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),Z5579,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3035 124),Z6270,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z934,Z4400,Z7706,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5283,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2500 49),Z5697,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3434,Z6548,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,Z6742,(R u65 Z128 65)⟩,⟨(R Z1199 u88 88),Z4618,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5404 u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2714 113),Z5954,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4162 u42 42) u106 106),Z6906,(R u65 Z434 65)⟩,⟨Z1382,Z5096,Z1382,Z1382⟩,⟨(R Z2107 u42 42),Z5505,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u24 Z2853 24),Z6118,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4300 u84 84),(R (R Z7361 u64 64) u128 128),(R u80 Z710 80)⟩,⟨(R u29 Z1507 29),Z5212,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2333 45),(R (R Z5610 u42 42) u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6380,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z988,(R (R Z4443 u42 42) u106 106),Z7749,Z988⟩,⟨(R Z1788 u39 39),(R Z5313 u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2519 113),(R (R Z5734 u42 42) u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3495,Z6578,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R (R Z6626 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1009,Z4512,Z7806,Z1009⟩,⟨Z1826,(R Z5339 u84 84),Z1826,Z1826⟩,⟨(R u113 Z2556 113),(R (R Z5773 u42 42) u106 106),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z3824,Z6800,Z247⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4680,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1972,Z5434,Z1972,Z1972⟩,⟨Z2772,Z6002,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z513 12),Z4206,(R (R Z7094 u64 64) u128 128),(R u12 Z513 12)⟩,⟨Z1415,(R (R Z5131 u42 42) u106 106),Z1415,Z1415⟩,⟨Z2229,Z5533,Z2229,Z2229⟩,⟨(R u113 Z2939 113),Z6184,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z819 80),Z4347,(R (R Z7521 u64 64) u128 128),(R u80 Z819 80)⟩,⟨(R u29 Z1565 29),(R (R Z5240 u42 42) u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2411 109),Z5645,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3205 u128 128),Z6434,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,Z6664,(R u65 Z62 65)⟩,⟨Z1114,Z4548,Z1114,Z1114⟩,⟨Z1848,(R Z5358 u84 84),Z1848,Z1848⟩,⟨(R u113 Z2603 113),Z5803,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z298,Z3868,Z6843,Z298⟩,⟨Z1328,Z4720,Z1328,Z1328⟩,⟨(R u103 Z2022 103),Z5458,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2792,Z6034,Z2792,Z2792⟩⟩,⟨⟨(R u12 Z567 12),Z4239,Z7238,(R u12 Z567 12)⟩,⟨(R u29 Z1472 29),Z5163,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u124 Z2274 124),Z5555,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3011,(R (R Z6232 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨Z894,Z4379,(R (R Z7611 u64 64) u128 128),Z894⟩,⟨(R u24 Z1617 24),(R (R Z5261 u42 42) u106 106),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u80 Z2468 80),Z5674,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3325,Z6518,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,Z6713,(R u1 Z100 1)⟩,⟨(R u24 Z1155 24),(R (R Z4595 u42 42) u106 106),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1864,(R Z5381 u84 84),Z1864,Z1864⟩,⟨(R Z2653 u60 60),(R (R Z5849 u42 42) u106 106),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4126 u84 84),Z6869,(R u8 Z357 8)⟩,⟨Z1354,(R Z5079 u84 84),Z1354,Z1354⟩,⟨(R Z2051 u39 39),(R (R Z5489 u42 42) u106 106),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2829 103),Z6082,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4270 u84 84),(R (R Z7282 u64 64) u128 128),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),(R Z5196 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),Z5586,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3080 124),Z6278,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z958,Z4408,(R (R Z7729 u64 64) u128 128),Z958⟩,⟨(R Z1736 u42 42),(R (R Z5294 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2507 113),Z5707,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3455,Z6556,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3767,Z6753,Z141⟩,⟨(R u24 Z1205 24),(R (R Z4651 u42 42) u106 106),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1936,(R Z5410 u84 84),Z1936,Z1936⟩,⟨Z2734,Z5962,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z447 65),Z4174,Z6924,(R u65 Z447 65)⟩,⟨Z1388,Z5102,Z1388,Z1388⟩,⟨(R Z2133 u106 106),Z5512,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2869,Z6134,Z2869,Z2869⟩⟩,⟨⟨Z724,(R Z4312 u84 84),Z7370,Z724⟩,⟨(R u93 Z1527 93),Z5217,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),Z5616,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3105,Z6392,Z3105,Z3105⟩⟩,⟨⟨Z993,Z4464,(R (R Z7758 u64 64) u128 128),Z993⟩,⟨(R u103 Z1797 103),(R Z5317 u84 84),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2524 49),Z5739,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3503,Z6586,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3564,(R (R Z6600 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z998,Z4478,Z7771,Z998⟩,⟨(R u103 Z1809 103),(R Z5323 u84 84),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2529 49),Z5746,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3793,(R (R Z6763 u64 64) u128 128),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u24 Z1210 24),(R (R Z4658 u42 42) u106 106),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1946,Z5418,Z1946,Z1946⟩,⟨Z2749,Z5976,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z471 12),Z4187,(R (R Z6991 u64 64) u128 128),(R u12 Z471 12)⟩,⟨Z1402,Z5111,Z1402,Z1402⟩,⟨Z2209,Z5519,Z2209,Z2209⟩,⟨(R Z2889 u88 88),Z6148,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z747 u16 16),Z4322,Z7383,(R Z747 u16 16)⟩,⟨(R u93 Z1532 93),Z5224,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2365 109),Z5623,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6410,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z6636,(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),(R (R Z4527 u42 42) u106 106),Z7818,(R u93 Z1076 93)⟩,⟨Z1831,(R (R (R Z5345 u42 42) u84 84) u106 106),Z1831,Z1831⟩,⟨(R u49 Z2576 49),Z5781,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z281,Z3845,Z6812,Z281⟩,⟨(R u93 Z1286 93),Z4691,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2004 103),Z5441,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2777,Z6012,Z2777,Z2777⟩⟩,⟨⟨Z550,Z4218,Z7129,Z550⟩,⟨(R u12 Z1425 12),(R (R Z5141 u42 42) u106 106),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2237,Z5541,Z2237,Z2237⟩,⟨(R (R Z2967 u42 42) u60 60),Z6202,(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4356,(R (R Z7551 u64 64) u128 128),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1580 93),Z5246,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5654,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3232 u64 64),Z6494,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,Z6676,(R u65 Z67 65)⟩,⟨Z1140,(R (R Z4564 u42 42) u106 106),Z1140,Z1140⟩,⟨Z1853,(R Z5367 u84 84),Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z5812,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3878,Z6850,(R Z326 u39 39)⟩,⟨Z1337,Z5059,Z1337,Z1337⟩,⟨(R u103 Z2027 103),(R (R Z5466 u42 42) u106 106),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2810 u39 39),Z6052,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z575 12),Z4250,Z7249,(R u12 Z575 12)⟩,⟨(R u93 Z1484 93),(R (R Z5176 u42 42) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),(R (R Z5568 u42 42) u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3028 124),Z6252,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z927,Z4388,(R (R Z7629 u64 64) u128 128),Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5270 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2479 80),(R (R Z5688 u42 42) u106 106),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3333,Z6534,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,Z6724,(R u65 Z115 65)⟩,⟨Z1186,Z4604,Z1186,Z1186⟩,⟨Z1869,(R Z5389 u84 84),Z1869,Z1869⟩,⟨(R u124 Z2665 124),Z5859,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u8 Z366 8),Z4135,(R (R Z6882 u64 64) u128 128),(R u8 Z366 8)⟩,⟨Z1359,Z5088,Z1359,Z1359⟩,⟨(R u103 Z2062 103),Z5495,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2840,Z6092,Z2840,Z2840⟩⟩,⟨⟨Z671,(R Z4280 u84 84),Z7330,Z671⟩,⟨Z1500,(R Z5203 u84 84),Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z5594,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3088 124),Z6360,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z980,Z4420,(R (R Z7740 u64 64) u128 128),Z980⟩,⟨(R Z1759 u106 106),Z5301,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2512 113),Z5719,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3463,(R (R Z6566 u64 64) u128 128),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z6608,(R u65 Z21 65)⟩,⟨(R u24 Z1002 24),(R (R Z4488 u42 42) u106 106),(R (R Z7786 u64 64) u128 128),(R u24 Z1002 24)⟩,⟨Z1819,(R Z5329 u84 84),Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z5756,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3810,Z6770,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u24 Z1214 24),(R (R Z4667 u42 42) u106 106),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1962,(R (R Z5424 u42 42) u106 106),Z1962,Z1962⟩,⟨Z2762,Z5988,Z2762,Z2762⟩⟩,⟨⟨(R Z506 u76 76),Z4194,(R (R Z7015 u64 64) u128 128),(R Z506 u76 76)⟩,⟨Z1408,Z5118,Z1408,Z1408⟩,⟨Z2217,(R (R Z5525 u42 42) u106 106),Z2217,Z2217⟩,⟨(R u49 Z2895 49),Z6156,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z756 80),Z4333,(R (R Z7396 u64 64) u128 128),(R u80 Z756 80)⟩,⟨(R u93 Z1536 93),Z5229,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2385 45),(R (R Z5634 u42 42) u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3176,Z6420,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R (R Z6650 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1091,Z4535,(R (R Z7836 u64 64) u128 128),Z1091⟩,⟨Z1835,(R Z5350 u84 84),Z1835,Z1835⟩,⟨(R u49 Z2586 49),Z5788,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z291,Z3852,Z6831,Z291⟩,⟨(R u93 Z1299 93),Z4702,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2009 103),(R (R Z5447 u42 42) u106 106),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2781,Z6020,Z2781,Z2781⟩⟩,⟨⟨Z557,(R (R Z4227 u42 42) u106 106),(R (R Z7157 u64 64) u128 128),Z557⟩,⟨(R u124 Z1443 124),(R (R Z5150 u42 42) u106 106),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2241,Z5546,Z2241,Z2241⟩,⟨(R u124 Z2973 124),Z6212,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4367,(R (R Z7563 u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z5251 u42 42) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2446,Z5659,Z2446,Z2446⟩,⟨(R Z3258 u128 128),Z6504,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,Z6692,(R u65 Z71 65)⟩,⟨(R Z1145 u88 88),Z4576,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1857,(R Z5372 u84 84),Z1857,Z1857⟩,⟨Z2626,(R (R Z5839 u42 42) u106 106),Z2626,Z2626⟩⟩,⟨⟨Z343,Z3882,Z6858,Z343⟩,⟨Z1345,Z5069,Z1345,Z1345⟩,⟨(R u8 Z2043 8),(R (R Z5474 u42 42) u106 106),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2818,Z6066,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z585 12),(R Z4256 u84 84),(R (R Z7264 u64 64) u128 128),(R u12 Z585 12)⟩,⟨(R u93 Z1488 93),Z5182,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2312 45),Z5573,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3032 124),Z6262,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4396 u42 42) u106 106),Z7691,(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5278 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2495 49),Z5693,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3382,Z6542,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,Z6737,(R u65 Z125 65)⟩,⟨(R Z1196 u88 88),Z4614,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z5401 u42 42) u84 84) u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2682 49),Z5868,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z406,Z4152,(R (R Z6900 u64 64) u128 128),Z406⟩,⟨Z1370,Z5092,Z1370,Z1370⟩,⟨Z2070,Z5501,Z2070,Z2070⟩,⟨Z2846,Z6104,Z2846,Z2846⟩⟩,⟨⟨(R Z695 u16 16),(R Z4292 u84 84),(R (R Z7352 u64 64) u128 128),(R Z695 u16 16)⟩,⟨(R u29 Z1504 29),Z5208,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,(R (R Z5601 u42 42) u106 106),Z2329,Z2329⟩,⟨(R u124 Z3098 124),Z6368,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z984 u84 84),Z4433,Z7746,(R Z984 u84 84)⟩,⟨(R Z1763 u106 106),Z5308,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2516 113),Z5724,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3489,Z6572,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,Z6616,(R u65 Z25 65)⟩,⟨(R u24 Z1006 24),Z4506,Z7798,(R u24 Z1006 24)⟩,⟨Z1823,(R Z5335 u84 84),Z1823,Z1823⟩,⟨(R u113 Z2553 113),(R (R Z5769 u42 42) u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3820,(R (R Z6778 u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R Z4672 u42 42) u106 106),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1967,Z5429,Z1967,Z1967⟩,⟨Z2769,Z5996,Z2769,Z2769⟩⟩,⟨⟨(R Z510 u106 106),Z4199,(R (R Z7035 u64 64) u128 128),(R Z510 u106 106)⟩,⟨Z1412,Z5123,Z1412,Z1412⟩,⟨Z2223,Z5530,Z2223,Z2223⟩,⟨(R u113 Z2928 113),Z6172,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4343 u42 42) u106 106),Z7498,(R u80 Z806 80)⟩,⟨(R u29 Z1556 29),Z5235,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2398 45),Z5639,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3182 u64 64),Z6428,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,Z6656,(R u1 Z43 1)⟩,⟨(R u24 Z1107 24),Z4540,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1840,(R Z5354 u84 84),Z1840,Z1840⟩,⟨(R u49 Z2590 49),(R (R Z5800 u42 42) u106 106),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3857,Z6840,(R Z295 u72 72)⟩,⟨Z1322,Z4716,Z1322,Z1322⟩,⟨(R u103 Z2015 103),Z5453,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2785,(R (R Z6028 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R Z561 u76 76),Z4232,(R (R Z7187 u64 64) u128 128),(R Z561 u76 76)⟩,⟨(R u29 Z1468 29),Z5159,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2251 12),(R (R Z5552 u42 42) u106 106),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u124 Z2987 124),Z6224,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4374,Z7597,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1594 93),Z5256,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5666,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3263,Z6512,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,(R (R Z6708 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u24 Z1149 24),Z4588,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1861,(R Z5377 u84 84),Z1861,Z1861⟩,⟨(R Z2650 u60 60),(R (R Z5845 u42 42) u106 106),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z347 u72 72),Z3958,(R (R Z6862 u64 64) u128 128),(R Z347 u72 72)⟩,⟨Z1349,(R Z5074 u84 84),Z1349,Z1349⟩,⟨(R u8 Z2048 8),Z5479,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2822,Z6076,Z2822,Z2822⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4264 u84 84),(R (R Z7271 u64 64) u128 128),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1492 93),(R Z5193 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),Z5580,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3041,Z6272,Z3041,Z3041⟩⟩,⟨⟨Z936,Z4402,(R (R Z7711 u64 64) u128 128),Z936⟩,⟨Z1712,Z5284,Z1712,Z1712⟩,⟨(R u49 Z2502 49),Z5700,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3451,Z6550,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R (R Z6747 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1200,Z4619,Z1200,Z1200⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5406 u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2719 113),Z5956,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4163 u42 42) u106 106),Z6909,(R u65 Z440 65)⟩,⟨Z1383,Z5098,Z1383,Z1383⟩,⟨(R u109 Z2121 109),Z5508,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u24 Z2856 24),Z6120,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4306 u84 84),Z7362,(R u80 Z712 80)⟩,⟨(R u29 Z1508 29),Z5213,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2337 45),Z5612,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3102 124),Z6382,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z4444 u42 42) u106 106),(R (R Z7753 u64 64) u128 128),(R u24 Z990 24)⟩,⟨Z1789,(R Z5314 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2521 113),(R (R Z5736 u42 42) u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3496,Z6580,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3616,(R (R Z6628 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1042,Z4515,(R (R Z7807 u64 64) u128 128),Z1042⟩,⟨Z1827,(R Z5340 u84 84),Z1827,Z1827⟩,⟨(R u113 Z2557 113),Z5775,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3825,(R (R Z6805 u64 64) u128 128),(R u8 Z261 8)⟩,⟨(R u24 Z1223 24),Z4686,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z1973,(R (R Z5436 u42 42) u106 106),Z1973,Z1973⟩,⟨Z2773,Z6004,Z2773,Z2773⟩⟩,⟨⟨(R u12 Z518 12),Z4208,Z7101,(R u12 Z518 12)⟩,⟨(R u12 Z1416 12),Z5133,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2230,(R (R Z5535 u42 42) u106 106),Z2230,Z2230⟩,⟨Z2942,Z6190,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4348,(R (R Z7530 u64 64) u128 128),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1566 29),Z5241,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2412 109),Z5646,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3206 u128 128),Z6436,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,Z6668,(R u65 Z63 65)⟩,⟨Z1127,Z4552,Z1127,Z1127⟩,⟨Z1849,(R Z5362 u84 84),Z1849,Z1849⟩,⟨(R u113 Z2604 113),Z5805,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3873,Z6846,(R Z299 u72 72)⟩,⟨Z1329,Z4730,Z1329,Z1329⟩,⟨(R u103 Z2023 103),Z5459,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2796,Z6036,Z2796,Z2796⟩⟩,⟨⟨(R u12 Z568 12),Z4240,Z7240,(R u12 Z568 12)⟩,⟨(R u29 Z1473 29),Z5164,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2276 124),Z5557,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3016,Z6238,Z3016,Z3016⟩⟩,⟨⟨Z906,Z4380,Z7612,Z906⟩,⟨(R (R Z1629 u16 16) u64 64),Z5262,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u80 Z2470 80),Z5675,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3326,Z6520,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3724,Z6714,(R u1 Z101 1)⟩,⟨(R u24 Z1158 24),(R (R Z4596 u42 42) u106 106),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1865,(R (R (R Z5383 u42 42) u84 84) u106 106),Z1865,Z1865⟩,⟨(R Z2654 u60 60),(R (R Z5852 u42 42) u106 106),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4128 u84 84),Z6872,(R u24 (R u8 Z359 8) 24)⟩,⟨Z1355,(R (R (R Z5081 u42 42) u84 84) u106 106),Z1355,Z1355⟩,⟨(R u103 Z2057 103),(R (R Z5490 u42 42) u106 106),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2830 103),Z6084,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4272 u84 84),(R (R Z7289 u64 64) u128 128),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),(R Z5198 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),Z5587,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3081 124),Z6284,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z959,Z4414,(R (R Z7731 u64 64) u128 128),Z959⟩,⟨(R Z1737 u42 42),(R (R Z5296 u42 42) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2508 113),Z5708,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3456,Z6560,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3769,Z6754,(R u12 (R u8 Z158 8) 12)⟩,⟨(R u24 Z1206 24),(R (R Z4652 u42 42) u106 106),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1937,(R Z5411 u84 84),Z1937,Z1937⟩,⟨Z2736,Z5964,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z452 65),Z4175,(R (R Z6931 u64 64) u128 128),(R u65 Z452 65)⟩,⟨Z1391,Z5103,Z1391,Z1391⟩,⟨Z2189,(R (R Z5514 u42 42) u106 106),Z2189,Z2189⟩,⟨Z2872,Z6138,Z2872,Z2872⟩⟩,⟨⟨Z741,Z4313,Z7371,Z741⟩,⟨(R u93 Z1528 93),Z5218,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2358 109),(R (R Z5618 u42 42) u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6398 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u24 Z994 24),Z4466,(R (R Z7762 u64 64) u128 128),(R u24 Z994 24)⟩,⟨(R u103 Z1798 103),(R Z5318 u84 84),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2525 49),Z5741,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3505,Z6588,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38336 ok38336)
