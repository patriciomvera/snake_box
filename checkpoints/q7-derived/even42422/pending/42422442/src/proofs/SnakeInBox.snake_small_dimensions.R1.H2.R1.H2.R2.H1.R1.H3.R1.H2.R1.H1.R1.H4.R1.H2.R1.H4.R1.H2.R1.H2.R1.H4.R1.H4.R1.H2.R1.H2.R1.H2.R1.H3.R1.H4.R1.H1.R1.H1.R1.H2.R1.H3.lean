import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s16868 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95668115193886) (lf 57349) (lf 57349)) (node (lf 131403384938639) (lf 91269531746326) (lf 131403384938639) (lf 131403384938639)) (lf 1585320401457315920) (lf 3277175)) (node (node (lf 5033287691) (lf 9371954891426951331886) (lf 5033287691) (lf 5033287691)) (node (lf 12819226783) (lf 1153056756349190192) (lf 12819226783) (lf 12819226783)) (lf 197919140266084) (lf 1008900885470511148)) (node (node (lf 46731190542357) (lf 1130512367248523272) (lf 46731190542357) (lf 46731190542357)) (lf 114912455598217) (lf 208914994790460) (lf 7822122127965194256400)) (node (node (lf 10773348927598900822020) (lf 138001863344196) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 103367511432038939215151126) (lf 3244337) (lf 139646432886808))) (node (node (node (lf 1409359877) (lf 7822320294045380313118) (lf 1409359877) (lf 1409359877)) (node (lf 64324987412517) (lf 11140792358) (lf 64324987412517) (lf 64324987412517)) (lf 1876163) (lf 89619861536784)) (node (node (lf 10537246853) (lf 1144030862041055284) (lf 10537246853) (lf 10537246853)) (lf 1728707) (lf 15906676909) (lf 109955995164726)) (node (node (lf 118208171532435) (lf 10403037198) (lf 118208171532435) (lf 118208171532435)) (lf 14966988999) (lf 17249067233) (lf 9664102416)) (node (node (lf 15637733513) (lf 78074452492296) (lf 15637733513) (lf 15637733513)) (lf 12691760790363645214744) (lf 3522881) (lf 1144037459110920216))) (node (node (node (lf 13221798021) (lf 1144008871808253996) (lf 13221798021) (lf 13221798021)) (node (lf 1548459) (lf 127556503011396) (lf 1548459) (lf 1548459)) (lf 7315693605) (lf 116559171977240)) (node (node (lf 10671480971) (lf 954873077803057216) (lf 10671480971) (lf 10671480971)) (lf 12027736542807803314182) (lf 9224480056519836713138) (lf 13422362691)) (node (node (lf 1302683) (lf 11812429872) (lf 1302683) (lf 1302683)) (lf 1843409) (lf 3244301) (lf 783712100156669976)) (node (node (lf 8633859947400709554314) (lf 90169349013516) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1126021967398977690) (lf 3277145) (lf 963856087936040988))) (node (node (node (lf 11208351879) (lf 954858784151830574) (lf 11208351879) (lf 11208351879)) (node (lf 4094009373) (lf 16509747288) (lf 4094009373) (lf 4094009373)) (lf 7449927751) (lf 13087506460)) (node (node (lf 10035389090457605734408) (lf 9371900862525073948744) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 57729259986953) (lf 17114783987) (lf 15033720928)) (node (node (lf 10551960982613777399822) (lf 2097179) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 134704470319301) (lf 3490079) (lf 1144001175226662936)) (node (node (lf 8707709976289488437388) (lf 135249460641806) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8523620447) (lf 3178857) (lf 9371846795140289593372)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008893184392462366) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 127553416003606) (lf 1450033) (lf 1450033)) (lf 140752589668560) (lf 3375485)) (node (node (lf 1155085) (lf 442420) (lf 1155085) (lf 1155085)) (node (lf 1441187619047702576) (lf 1044949469739286608) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 197919140249672) (lf 1008901984982138926)) (node (node (lf 117108525670547) (lf 1130538755527983112) (lf 117108525670547) (lf 117108525670547)) (lf 1486246156182241290) (lf 2089087) (lf 6420178585559972954128)) (node (node (lf 10847144912192639614982) (lf 1130517868967493702) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 999917328870719638) (lf 3408183) (lf 123151745286168))) (node (node (node (lf 2483134469) (lf 117658348077086) (lf 2483134469) (lf 2483134469)) (node (lf 11363716799950764785700) (lf 107763951239216) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 1892515) (lf 89619861782544)) (node (node (lf 1171471) (lf 1144037459110920244) (lf 1171471) (lf 1171471)) (lf 97926681115941660810297348) (lf 1648378493627318318) (lf 1335350)) (node (node (lf 117657878806662) (lf 1130512367651176462) (lf 117657878806662) (lf 117657878806662)) (lf 16040845511) (lf 3219847) (lf 9664200720)) (node (node (lf 1908901) (lf 108860778528776) (lf 1908901) (lf 1908901)) (lf 778323) (lf 3293509) (lf 711654506655629340))) (node (node (node (lf 2617319431) (lf 116559775957036) (lf 2617319431) (lf 2617319431)) (node (lf 1466523) (lf 13288276038) (lf 1466523) (lf 1466523)) (lf 15638241477) (lf 123156241842200)) (node (node (lf 6420178585566483398790) (lf 963886874261880896) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15503909063) (lf 16443662549) (lf 1008922875703066708)) (node (node (lf 10478020865789331144716) (lf 16845930564) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 14430150867) (lf 3408153) (lf 900805692213133336)) (node (node (lf 26941055082509) (lf 17181016076) (lf 26941055082509) (lf 26941055082509)) (lf 6510321693) (lf 3539291) (lf 85766202376220))) (node (node (node (lf 13356032135) (lf 1144009971319963694) (lf 13356032135) (lf 13356032135)) (node (lf 12684984476) (lf 135255768875116) (lf 12684984476) (lf 12684984476)) (lf 6912794663) (lf 86865915412510)) (node (node (lf 114910844559503) (lf 139651399532616) (lf 114910844559503) (lf 114910844559503)) (lf 57730333745221) (lf 16577781975) (lf 17046986878)) (node (node (lf 999903581552459918) (lf 1130512369127571492) (lf 999903581552459918) (lf 999903581552459918)) (lf 134704470204565) (lf 3227941) (lf 1008900880973791256)) (node (node (lf 26941189316623) (lf 91269397528596) (lf 26941189316623) (lf 26941189316623)) (lf 8523603999) (lf 3342697) (lf 9371900838335818137628)))) (node (node (node (node (lf 1335429) (lf 10603642910) (lf 1335429) (lf 1335429)) (node (lf 35737416605713) (lf 108862657576996) (lf 35737416605713) (lf 35737416605713)) (lf 827459) (lf 3506557)) (node (node (lf 9731940491) (lf 524340) (lf 9731940491) (lf 9731940491)) (lf 175926223028272) (lf 1908937) (lf 109955995164724)) (node (node (lf 116558702747794) (lf 1130511268005314572) (lf 116558702747794) (lf 116558702747794)) (lf 14832771213) (lf 141304358953151) (lf 774698304234946576)) (node (node (lf 1368229) (lf 138002668650576) (lf 1368229) (lf 1368229)) (lf 53332287348821) (lf 3440955) (lf 1008916274136809496))) (node (node (node (lf 9463472261) (lf 139648580960286) (lf 9463472261) (lf 9463472261)) (node (lf 11437512784544503578662) (lf 127555160834096) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1990851) (lf 89620666875928)) (node (node (lf 96216999387275) (lf 524342) (lf 96216999387275) (lf 96216999387275)) (lf 13490495621) (lf 17114718383) (lf 117653516083264)) (node (node (lf 48929945329673) (lf 10403086356) (lf 48929945329673) (lf 48929945329673)) (lf 130855843971214) (lf 3514795) (lf 109960827043856)) (node (node (lf 15637815433) (lf 17180983304) (lf 15637815433) (lf 15637815433)) (lf 1810643) (lf 3293511) (lf 9371657643955939688476))) (node (node (node (lf 4764852231) (lf 139649520484396) (lf 4764852231) (lf 4764852231)) (node (lf 1548349) (lf 135253218738246) (lf 1548349) (lf 1548349)) (lf 16443547813) (lf 548888)) (node (node (lf 44531361898509) (lf 1008923970718318656) (lf 44531361898509) (lf 44531361898509)) (lf 48933166964805) (lf 69826975260759) (lf 14227767363)) (node (node (lf 846763051944411276) (lf 1269848) (lf 846763051944411276) (lf 846763051944411276)) (lf 14430134419) (lf 3391773) (lf 10469212184)) (node (node (lf 59926403915789) (lf 91268994875406) (lf 59926403915789) (lf 59926403915789)) (lf 15101305045) (lf 3473761) (lf 1144000075715231772))) (node (node (node (lf 9739988966106397196292) (lf 9371846805035894243374) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4362592287) (lf 135256305746036) (lf 4362592287) (lf 4362592287)) (lf 15638257831) (lf 10940039198)) (node (node (lf 3422724115) (lf 123159664394326) (lf 3422724115) (lf 3422724115)) (lf 48933703852041) (lf 2023657) (lf 79168461275152)) (node (node (lf 352291) (lf 1130537657895387172) (lf 352291) (lf 352291)) (lf 1098995421161226388) (lf 3211559) (lf 1144009971319816216)) (node (node (lf 61026049810471) (lf 9932832788) (lf 61026049810471) (lf 61026049810471)) (lf 17114587351) (lf 3244399) (lf 123155772080156)))) (node (node (node (node (lf 1335435) (lf 963857187447767070) (lf 1335435) (lf 1335435)) (node (lf 11879686289) (lf 96768163708966) (lf 11879686289) (lf 11879686289)) (lf 942147) (lf 3408255)) (node (node (lf 95118293082253) (lf 13422362676) (lf 95118293082253) (lf 95118293082253)) (lf 614467) (lf 1941613) (lf 123158389325876)) (node (node (lf 30238650343447) (lf 1130533258238197772) (lf 30238650343447) (lf 30238650343447)) (lf 120960239304844) (lf 9445881521099734106334) (lf 95667175669776)) (node (node (lf 11879637129) (lf 138004682096728) (lf 11879637129) (lf 11879637129)) (lf 48934106505241) (lf 3375425) (lf 1144030862041055256))) (node (node (node (lf 11074117765) (lf 11543150636) (lf 11074117765) (lf 11074117765)) (node (lf 516123) (lf 17181311024) (lf 516123) (lf 516123)) (lf 7852597349) (lf 4496736280)) (node (node (lf 96217938927759) (lf 14362001462) (lf 96217938927759) (lf 96217938927759)) (lf 15369543813) (lf 16443662547) (lf 139648916504640)) (node (node (lf 1261056275853246472) (lf 1130534358420930582) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 53331750363153) (lf 3227913) (lf 123154966773776)) (node (node (lf 7181033515) (lf 936823495189987336) (lf 7181033515) (lf 7181033515)) (lf 2056415) (lf 3178833) (lf 8264925057125391384604))) (node (node (node (lf 9597689991) (lf 900815587817996334) (lf 9597689991) (lf 9597689991)) (node (lf 532541) (lf 17181573200) (lf 532541) (lf 532541)) (lf 7986815079) (lf 89620667170844)) (node (node (lf 26939175837705) (lf 1144037459110920256) (lf 26939175837705) (lf 26939175837705)) (lf 57729796874311) (lf 69826975031351) (lf 1008923970718318659)) (node (node (lf 8117414155484147122316) (lf 16846274670) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 64327403610133) (lf 3359007) (lf 900806791724777496)) (node (node (lf 6936768500368374268044) (lf 114358739402766) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14832803997) (lf 3162467) (lf 1144000075715313692))) (node (node (node (lf 9740205143287027277828) (lf 9371900848231422787630) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8523341879) (lf 1153029268558086192) (lf 8523341879) (lf 8523341879)) (lf 16577781959) (lf 94568939159596)) (node (node (lf 14161207443) (lf 9127026696) (lf 14161207443) (lf 14161207443)) (lf 128106595147973) (lf 140753999134952) (lf 963849490866044944)) (node (node (lf 1400995) (lf 1130538757541249062) (lf 1400995) (lf 1400995)) (lf 65426915254343) (lf 3391789) (lf 4295409688)) (node (node (lf 97318524477583) (lf 135249863294996) (lf 97318524477583) (lf 97318524477583)) (lf 17114587295) (lf 3277173) (lf 774706001621647390))))) (node (node (node (node (node (lf 548869) (lf 9371729702649489375262) (lf 548869) (lf 548869)) (node (lf 7010555477762724118670) (lf 96767089967126) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1585320401323098192) (lf 3449251)) (node (node (lf 9597722763) (lf 139649654702126) (lf 9597722763) (lf 9597722763)) (node (lf 17114325167) (lf 936856480538820676) (lf 17114325167) (lf 17114325167)) (lf 1621353597059760200) (lf 11544059948)) (node (node (lf 46732801155093) (lf 137997836812296) (lf 46732801155093) (lf 46732801155093)) (lf 1044949476249747652) (lf 208914994659388) (lf 85771570872336)) (node (node (lf 1026915284114751620) (lf 1130531062973005892) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 118211661586583) (lf 3391797) (lf 109955995140120))) (node (node (node (lf 2483101701) (lf 109961766567966) (lf 2483101701) (lf 2483101701)) (node (lf 64325524299813) (lf 130853024677926) (lf 64325524299813) (lf 64325524299813)) (lf 1876131) (lf 734172510832263184)) (node (node (lf 11610988677) (lf 14362001460) (lf 11610988677) (lf 11610988677)) (lf 1613893) (lf 130307833233580) (lf 116559171977270)) (node (node (lf 118208171532423) (lf 16845488142) (lf 118208171532423) (lf 118208171532423)) (lf 16040730823) (lf 17249059040) (lf 1143993478645448720)) (node (node (lf 1450149) (lf 81372987424776) (lf 1450149) (lf 1450149)) (lf 778333) (lf 3547567) (lf 17046683672))) (node (node (node (lf 1105927) (lf 954857684640202796) (lf 1105927) (lf 1105927)) (node (lf 2056381) (lf 135253084520516) (lf 2056381) (lf 2056381)) (lf 7852564517) (lf 116553870237720)) (node (node (lf 96217938911367) (lf 963880277192015936) (lf 96217938911367) (lf 96217938911367)) (lf 98531217821732469624815622) (lf 2007157) (lf 13423370312)) (node (node (lf 1269907) (lf 16845766704) (lf 1269907) (lf 1269907)) (lf 1712273) (lf 3211535) (lf 85765396856856)) (node (node (lf 1417261) (lf 96766418878476) (lf 1417261) (lf 1417261)) (lf 1810525) (lf 3359067) (lf 1008892084880834588))) (node (node (node (lf 13355835527) (lf 963865983540789294) (lf 13355835527) (lf 13355835527)) (node (lf 499757) (lf 2097240) (lf 499757) (lf 499757)) (lf 7449927719) (lf 86865915314206)) (node (node (lf 79724190736521) (lf 117661166649416) (lf 79724190736521) (lf 79724190736521)) (lf 48933703852101) (lf 16577880279) (lf 15033172035)) (node (node (lf 122606218043535) (lf 2097307) (lf 122606218043535) (lf 122606218043535)) (lf 117112149942421) (lf 3522847) (lf 94561490010136)) (node (node (lf 1433647) (lf 17181032462) (lf 1433647) (lf 1433647)) (lf 6510338079) (lf 3211625) (lf 7896161312436369653788)))) (node (node (node (node (lf 1106053) (lf 10603626526) (lf 1106053) (lf 1106053)) (node (lf 35737416622125) (lf 130851950936086) (lf 35737416622125) (lf 35737416622125)) (lf 140752589652176) (lf 3391869)) (node (node (lf 15944059559947) (lf 116553870213172) (lf 15944059559947) (lf 15944059559947)) (lf 1441187619047702576) (lf 15638257865) (lf 11677319203)) (node (node (lf 117108525670533) (lf 16845471756) (lf 117108525670533) (lf 117108525670533)) (lf 14832771269) (lf 1720444884563640382) (lf 711647909451644944)) (node (node (lf 11745419399) (lf 138001997561926) (lf 11745419399) (lf 11745419399)) (lf 1108007568553951382) (lf 3424567) (lf 524312))) (node (node (node (lf 2483200005) (lf 9371909846634584522782) (lf 2483200005) (lf 2483200005)) (node (lf 11363716799950764785684) (lf 108863462883376) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 1990891) (lf 954842291477438480)) (node (node (lf 25840603766799) (lf 17046683700) (lf 25840603766799) (lf 25840603766799)) (lf 11953940565910645915652) (lf 13503584176538450182190) (lf 548918)) (node (node (lf 117658348609670) (lf 137998239465486) (lf 117658348609670) (lf 117658348609670)) (lf 16040648847) (lf 3227907) (lf 1143993478645547024)) (node (node (lf 15637717129) (lf 9127526408) (lf 15637717129) (lf 15637717129)) (lf 778267) (lf 3162439) (lf 711654507326717980))) (node (node (node (lf 4764803079) (lf 9371900847131911159852) (lf 4764803079) (lf 4764803079)) (node (lf 2056363) (lf 127556637229126) (lf 2056363) (lf 2056363)) (lf 15906676933) (lf 123151745310744)) (node (node (lf 1187857) (lf 1008922871206674496) (lf 1187857) (lf 1187857)) (lf 14430036103) (lf 16443547861) (lf 1008922871206674499)) (node (node (lf 10478164998020038606868) (lf 13288128539) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 16309199059) (lf 3424537) (lf 954848888546885656)) (node (node (lf 59926672416805) (lf 81373390077966) (lf 59926672416805) (lf 59926672416805)) (lf 761941) (lf 3318163) (lf 963856087936057372))) (node (node (node (lf 1122313) (lf 7822320302841473335342) (lf 1122313) (lf 1122313)) (node (lf 1564735) (lf 17181802604) (lf 1564735) (lf 1564735)) (lf 16040927463) (lf 900806791725080606)) (node (node (lf 114908697043081) (lf 117661971955796) (lf 114908697043081) (lf 114908697043081)) (lf 48933166948361) (lf 2023669) (lf 17046683715)) (node (node (lf 8191210140077751713934) (lf 137999715860516) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1098999269653364932) (lf 3260709) (lf 11543085080)) (node (node (lf 61026184060967) (lf 96766955749396) (lf 61026184060967) (lf 61026184060967)) (lf 1843423) (lf 3178861) (lf 8265105201110486532124)))) (node (node (node (node (lf 1204359) (lf 1144001175226859550) (lf 1204359) (lf 1204359)) (node (lf 1369121227842879504) (lf 129753378816036) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 942183) (lf 3539325)) (node (node (lf 10537246859) (lf 139646432968756) (lf 10537246859) (lf 10537246859)) (lf 175926223011888) (lf 7449976939) (lf 116559171977268)) (node (node (lf 116558232961156) (lf 1130512367516958732) (lf 116558232961156) (lf 116558232961156)) (lf 15906513037) (lf 141304358887615) (lf 94567664025616)) (node (node (lf 11208532105) (lf 1130534362313244752) (lf 11208532105) (lf 11208532105)) (lf 48934106603545) (lf 3473723) (lf 13422362648))) (node (node (node (lf 10000343173) (lf 95669054717996) (lf 10000343173) (lf 10000343173)) (node (lf 11437512784544503578646) (lf 129754184122416) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1990819) (lf 86865915133976)) (node (node (lf 9731956875) (lf 963880277192015926) (lf 9731956875) (lf 9731956875)) (lf 125907571875973) (lf 1144045712696983726) (lf 123156241842240)) (node (node (lf 1261021641035644936) (lf 1130512368053829652) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 130856783577230) (lf 3547567) (lf 116557896908816)) (node (node (lf 1908873) (lf 7674728314962298044424) (lf 1908873) (lf 1908873)) (lf 2056413) (lf 3342663) (lf 9371720694350722990108))) (node (node (node (lf 2617434119) (lf 1008901980485484590) (lf 2617434119) (lf 2617434119)) (node (lf 4362575925) (lf 17181491270) (lf 4362575925) (lf 4362575925)) (lf 15369543845) (lf 774708756574732316)) (node (node (lf 26939175854089) (lf 14362001472) (lf 26939175854089) (lf 26939175854089)) (lf 57729259987013) (lf 69826975260727) (lf 14228676692)) (node (node (lf 990878240020267148) (lf 2056280) (lf 990878240020267148) (lf 990878240020267148)) (lf 1744981) (lf 3440925) (lf 1144000075715018776)) (node (node (lf 90673421238059478307651620) (lf 96766553096206) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1843421) (lf 3490145) (lf 954848888547180572))) (node (node (node (lf 9740205138888510980100) (lf 7896161322331974303790) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8523358271) (lf 17181868148) (lf 8523358271) (lf 8523358271)) (lf 16577847527) (lf 10603749406)) (node (node (lf 10134659219) (lf 139652339056726) (lf 10134659219) (lf 10134659219)) (lf 57729796874249) (lf 2105589) (lf 79169132363792)) (node (node (lf 417827) (lf 1130538757407031332) (lf 417827) (lf 417827)) (lf 1098999269653250196) (lf 3227943) (lf 109955995041816)) (node (node (lf 61026049777679) (lf 127553281785876) (lf 61026049777679) (lf 61026049777679)) (lf 14967038111) (lf 3285391) (lf 9371954881531346681884)))) (node (node (node (node (lf 1335443) (lf 1008893184392560670) (lf 1335443) (lf 1335443)) (node (lf 97318457409680) (lf 107763280150566) (lf 97318457409680) (lf 97318457409680)) (lf 106994141370981130044981282) (lf 3441023)) (node (node (lf 10537279629) (lf 1144024264971190324) (lf 10537279629) (lf 10537279629)) (lf 680003) (lf 7315742765) (lf 1335348)) (node (node (lf 47830836387863) (lf 1130534357749841932) (lf 47830836387863) (lf 47830836387863)) (lf 129756332327052) (lf 9445881521099733975230) (lf 9371729694952907980816)) (node (node (lf 15637815463) (lf 1130534364192292972) (lf 15637815463) (lf 15637815463)) (lf 53332287332425) (lf 3408193) (lf 14362001432))) (node (node (node (lf 13221601413) (lf 1144008871808237612) (lf 13221601413) (lf 13221601413)) (node (lf 417835) (lf 108864805060676) (lf 417835) (lf 417835)) (lf 7047258181) (lf 4496818200)) (node (node (lf 10671497359) (lf 15033172022) (lf 10671497359) (lf 10671497359)) (lf 8412670170696942895236) (lf 16577880275) (lf 139646432993344)) (node (node (lf 237595) (lf 16845668388) (lf 237595) (lf 237595)) (lf 1513262256791027728) (lf 3293449) (lf 139647641436176)) (node (node (lf 11745468587) (lf 8560226073697495678984) (lf 11745468587) (lf 11745468587)) (lf 1826971) (lf 3244369) (lf 95667980976156))) (node (node (node (lf 10134560903) (lf 963865983540707374) (lf 10134560903) (lf 10134560903)) (node (lf 4094074925) (lf 15570108504) (lf 4094074925) (lf 4094074925)) (lf 7047274567) (lf 954852741669879836)) (node (node (lf 44531361882121) (lf 17046683712) (lf 44531361882121) (lf 44531361882121)) (lf 44535120453641) (lf 13798732086116386390102) (lf 14362632278)) (node (node (lf 1302559) (lf 16509747227) (lf 1302559) (lf 1302559)) (lf 102762974726248130400632900) (lf 3408159) (lf 954849988058529816)) (node (node (lf 8707709976289488486564) (lf 9530179598) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1810589) (lf 3195235) (lf 7822320292945868685340))) (node (node (node (lf 13490069641) (lf 8265105211006091182126) (lf 13490069641) (lf 13490069641)) (node (lf 4228243487) (lf 891809489148756016) (lf 4228243487) (lf 4228243487)) (lf 16577781927) (lf 94568939175980)) (node (node (lf 1220629) (lf 16845438984) (lf 1220629) (lf 1220629)) (lf 110514274869385) (lf 2089211) (lf 9663873040)) (node (node (lf 1466531) (lf 138000521166896) (lf 1466531) (lf 1466531)) (lf 48934106488855) (lf 3359023) (lf 116553870131224)) (node (node (lf 131403519221927) (lf 17181081620) (lf 131403519221927) (lf 131403519221927)) (lf 1843297) (lf 3162487) (lf 94568603549726))))) (node (node (node (node (node (lf 286727) (lf 86865713987614) (lf 286727) (lf 286727)) (node (lf 8781505959783715651750) (lf 108861718052886) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 141302345474257) (lf 3187075)) (node (node (lf 11476787339) (lf 4295409716) (lf 11476787339) (lf 11476787339)) (node (lf 17114325151) (lf 8560226106682844512324) (lf 17114325151) (lf 17114325151)) (lf 1621353597059760200) (lf 95668450803758)) (node (node (lf 29139004465157) (lf 1130531058946473992) (lf 29139004465157) (lf 29139004465157)) (lf 1044945627757707400) (lf 208914457788476) (lf 9371648630159615164432)) (node (node (lf 1368103) (lf 1130534361507938372) (lf 1368103) (lf 1368103)) (lf 135804116066455) (lf 3424565) (lf 116553870213144))) (node (node (node (lf 4630585349) (lf 116558836432926) (lf 4630585349) (lf 4630585349)) (node (lf 64324987297813) (lf 135251071254566) (lf 64324987297813) (lf 64324987297813)) (lf 1990887) (lf 774708755769425936)) (node (node (lf 11611119757) (lf 1144031961552699444) (lf 11611119757) (lf 11611119757)) (lf 11953868501719538221060) (lf 1957999) (lf 116553870237750)) (node (node (lf 86871553228934) (lf 1130493675953225742) (lf 86871553228934) (lf 86871553228934)) (lf 14027382927) (lf 3187075) (lf 9664118800)) (node (node (lf 11879620745) (lf 82472499068936) (lf 11879620745) (lf 11879620745)) (lf 761939) (lf 3178821) (lf 6420178592157042720796))) (node (node (node (lf 1006706695) (lf 11543248940) (lf 1006706695) (lf 1006706695)) (node (lf 1564827) (lf 17181474884) (lf 1564827) (lf 1564827)) (lf 6778560549) (lf 117658683621400)) (node (node (lf 10671480967) (lf 1008916274136809536) (lf 10671480967) (lf 10671480967)) (lf 14430052551) (lf 7852433461) (lf 1144024264971190339)) (node (node (lf 1269899) (lf 13153894427) (lf 1269899) (lf 1269899)) (lf 14027399313) (lf 3244303) (lf 85765531074584)) (node (node (lf 24741897609229) (lf 9395961868) (lf 24741897609229) (lf 24741897609229)) (lf 6510321749) (lf 3391835) (lf 10469408796))) (node (node (node (lf 11208417415) (lf 1008901980485582894) (lf 11208417415) (lf 11208417415)) (node (lf 499741) (lf 135255500439656) (lf 499741) (lf 499741)) (lf 7986798663) (lf 89620801306654)) (node (node (lf 97316511015053) (lf 9371909869724328706120) (lf 97316511015053) (lf 97316511015053)) (lf 57729796874309) (lf 17114783975) (lf 15033983072)) (node (node (lf 855771350710796430) (lf 2097403) (lf 855771350710796430) (lf 855771350710796430)) (lf 134705007206597) (lf 3178789) (lf 94562295316504)) (node (node (lf 26941189349415) (lf 82473304375316) (lf 26941189349415) (lf 26941189349415)) (lf 8523604055) (lf 3260777) (lf 8265096193911231774748)))) (node (node (node (node (lf 1138821) (lf 1144001175226843166) (lf 1138821) (lf 1138821)) (node (lf 26941189365777) (lf 135249997512726) (lf 26941189365777) (lf 26941189365777)) (lf 843877) (lf 3416479)) (node (node (lf 24740957921293) (lf 117653516058676) (lf 24740957921293) (lf 24740957921293)) (lf 175926223028284) (lf 15638241481) (lf 11678277678)) (node (node (lf 85771907383428) (lf 1130493675819008012) (lf 85771907383428) (lf 85771907383428)) (lf 15906513093) (lf 1720444884563509310) (lf 711647910256951312)) (node (node (lf 1035923583015338118) (lf 1130534361642156102) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1108003719927611542) (lf 3359035) (lf 139646432968728))) (node (node (node (lf 4630683653) (lf 123155906297886) (lf 4630683653) (lf 4630683653)) (node (lf 65424633159703) (lf 114361021104176) (lf 65424633159703) (lf 65424633159703)) (lf 1925315) (lf 10939924496)) (node (node (lf 9961376916589078724614) (lf 116553870213174) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 14295834821) (lf 17114718443) (lf 109955995164736)) (node (node (lf 48929945346069) (lf 1130534357884059662) (lf 48929945346069) (lf 48929945346069)) (lf 130856783577286) (lf 3285391) (lf 7822320286348798918672)) (node (node (lf 1450121) (lf 127552476479496) (lf 1450121) (lf 1450121)) (lf 12765570287955020955674) (lf 3211591) (lf 8264852999531353325596))) (node (node (node (lf 1543626759) (lf 117659287601196) (lf 1543626759) (lf 1543626759)) (node (lf 2056347) (lf 129755660517446) (lf 2056347) (lf 2056347)) (lf 15906676901) (lf 286744)) (node (node (lf 9346855575561) (lf 14227767360) (lf 9346855575561) (lf 9346855575561)) (lf 8486466154191170060422) (lf 134706416615636) (lf 1008922877850550356)) (node (node (lf 10478164998020038606860) (lf 16845946950) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 14295916691) (lf 3490073) (lf 963856087935844376)) (node (node (lf 59926672416781) (lf 82472901722126) (lf 59926672416781) (lf 59926672416781)) (lf 6241820701) (lf 3375457) (lf 1008892084880850972))) (node (node (node (lf 40133315338247) (lf 7896107279136445759534) (lf 40133315338247) (lf 40133315338247)) (node (lf 4362592311) (lf 135255903092846) (lf 4362592311) (lf 4362592311)) (lf 16577798375) (lf 963857187447791646)) (node (node (lf 792713258540826760) (lf 123159530176596) (lf 792713258540826760) (lf 792713258540826760)) (lf 57729259970569) (lf 17249001705) (lf 702640708586242064)) (node (node (lf 303139) (lf 1130533259848810532) (lf 303139) (lf 303139)) (lf 990909030104334484) (lf 3309861) (lf 95661806960664)) (node (node (lf 61026184060943) (lf 108861583835156) (lf 61026184060943) (lf 61026184060943)) (lf 15101321375) (lf 3162479) (lf 117658213859356)))) (node (node (node (node (lf 1335431) (lf 900806791725056030) (lf 1335431) (lf 1335431)) (node (lf 11879702701) (lf 135250937036836) (lf 11879702701) (lf 11879702701)) (lf 843843) (lf 3359103)) (node (node (lf 11610988683) (lf 954873077803057204) (lf 11610988683) (lf 11610988683)) (lf 565315) (lf 16040960235) (lf 123156241842228)) (node (node (lf 116558702747780) (lf 85221547114508) (lf 116558702747780) (lf 116558702747780)) (lf 15906414733) (lf 141304358756543) (lf 783705504295010320)) (node (node (lf 15637733541) (lf 138004279394392) (lf 15637733541) (lf 15637733541)) (lf 53332287348809) (lf 3506491) (lf 1144024264971190296))) (node (node (node (lf 13221568645) (lf 94562295382060) (lf 13221568645) (lf 13221568645)) (node (lf 516157) (lf 134152230699056) (lf 516157) (lf 516157)) (lf 8929278100447367282850) (lf 94568939094040)) (node (node (lf 96216999387271) (lf 13422362678) (lf 96216999387271) (lf 96216999387271)) (lf 15369674949) (lf 7986913395) (lf 1335360)) (node (node (lf 1261056275853262868) (lf 1130534358286712852) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 130856783495310) (lf 3178761) (lf 9371900831738748370960)) (node (node (lf 1044931881714614408) (lf 882780299661443080) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1810587) (lf 3244363) (lf 7822203199355556839452))) (node (node (node (lf 4764917767) (lf 11677368366) (lf 4764917767) (lf 4764917767)) (node (lf 4362575917) (lf 13959364688) (lf 4362575917) (lf 4362575917)) (lf 1892455) (lf 89620667072540)) (node (node (lf 44531361898505) (lf 1144031961552699456) (lf 44531361898505) (lf 44531361898505)) (lf 40136939708425) (lf 69826975162455) (lf 1144030866671910996)) (node (node (lf 990895282651873428) (lf 15570108443) (lf 990895282651873428) (lf 990895282651873428)) (lf 64327403610181) (lf 3490077) (lf 783713199668314136)) (node (node (lf 90673421238059478307651596) (lf 107761669537806) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 15101304989) (lf 3514795) (lf 963856087936139292))) (node (node (node (lf 9740205143286557491204) (lf 8265096203806836424750) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4228309039) (lf 17181884534) (lf 4228309039) (lf 4228309039)) (lf 16040911047) (lf 1144001175226966046)) (node (node (lf 12013707411) (lf 139653010145376) (lf 12013707411) (lf 12013707411)) (lf 57730333745161) (lf 2007273) (lf 900799095143333904)) (node (node (lf 1351843) (lf 1130512369261789222) (lf 1351843) (lf 1351843)) (lf 1761367) (lf 3309863) (lf 426008)) (node (node (lf 91277957943850287122169894) (lf 130851816718356) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 2089183) (lf 3482023) (lf 139648446742556)))) (node (node (node (node (lf 7158066364012550996100) (lf 10603724830) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691421747) (lf 108862791794726) (lf 3691421747) (lf 3691421747)) (lf 1892581) (lf 3506559)) (node (node (lf 11611021453) (lf 963886874261880884) (lf 11611021453) (lf 11611021453)) (lf 1614019) (lf 1639370194860933164) (lf 139646432993332)) (node (node (lf 47832447000599) (lf 1130538755796418572) (lf 47832447000599) (lf 47832447000599)) (lf 129757137731724) (lf 9445881521099197104318) (lf 79169132593168)) (node (node (lf 1368201) (lf 1130537662861443182) (lf 1368201) (lf 1368201)) (lf 53332287332377) (lf 3440961) (lf 1144031961552699416))) (node (node (node (lf 11074183301) (lf 963864884029079596) (lf 11074183301) (lf 11074183301)) (node (lf 11584834534455200006170) (lf 114362363281476) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 7047258149) (lf 109962102112280)) (node (node (lf 11745239183) (lf 1144037459110920246) (lf 11745239183) (lf 11745239183)) (lf 12027736550504451858498) (lf 16577880243) (lf 954873077803057219)) (node (node (lf 253979) (lf 16845684774) (lf 253979) (lf 253979)) (lf 184723389874192) (lf 3326217) (lf 711654505045000216)) (node (node (lf 11611234443) (lf 1044909887320686600) (lf 11611234443) (lf 11611234443)) (lf 2056403) (lf 3424597) (lf 9371729701549977747484))) (node (node (node (lf 13355786375) (lf 1008901980485500974) (lf 13355786375) (lf 13355786375)) (node (lf 4094074909) (lf 15838576728) (lf 4094074909) (lf 4094074909)) (lf 7047274535) (lf 10940022812)) (node (node (lf 44533509398541) (lf 8265096218100487585864) (lf 44533509398541) (lf 44533509398541)) (lf 57730333745223) (lf 13798732086116386258998) (lf 14362001475)) (node (node (lf 10551816850382935736334) (lf 16510050422) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 102762089264516544363790356) (lf 3440927) (lf 963857187447488536)) (node (node (lf 8707655931444491223180) (lf 127552879132686) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1826911) (lf 3228003) (lf 7896107269240841109532))) (node (node (node (lf 900799099506311300) (lf 117659421818926) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8523341871) (lf 140749300236336) (lf 8523341871) (lf 8523341871)) (lf 15503777959) (lf 94568939257900)) (node (node (lf 29139004465171) (lf 1130493675550572552) (lf 29139004465171) (lf 29139004465171)) (lf 128106595147913) (lf 2056435) (lf 1143993478645219344)) (node (node (lf 1351717) (lf 140754334122032) (lf 1351717) (lf 1351717)) (lf 65426915254295) (lf 3457327) (lf 123151745204248)) (node (node (lf 131404458762415) (lf 1153018271562596372) (lf 131404458762415) (lf 131404458762415)) (lf 1585320401457348696) (lf 3228023) (lf 783713200876404766))))) (node (node (node (node (node (lf 548871) (lf 954849988058710046) (lf 548871) (lf 548871)) (node (lf 8781505959783715651726) (lf 10067050518) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 123709958095056) (lf 3219847)) (node (node (lf 765696608578928779) (lf 123151745204276) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 139650795946142) (lf 1044942872669519940) (lf 139650795946142) (lf 139650795946142)) (lf 197919140266056) (lf 95668450885678)) (node (node (lf 46732801187861) (lf 1130533257969762312) (lf 46732801187861) (lf 46732801187861)) (lf 1044949476249731208) (lf 1711431637323710524) (lf 6346391609265000529936)) (node (node (lf 10847144907794593103878) (lf 1130537660042870852) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1108007568553951430) (lf 3359031) (lf 117653516058648))) (node (node (node (lf 1409392645) (lf 9371900839435329765406) (lf 1409392645) (lf 1409392645)) (node (lf 11363464594523139899412) (lf 17181229094) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1892547) (lf 89619861766160)) (node (node (lf 6346382602072256233604) (lf 15033172020) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 11953940559313576148996) (lf 69826438324271) (lf 123156241842230)) (node (node (lf 117658348609682) (lf 1130511268139532302) (lf 117658348609682) (lf 117658348609682)) (lf 16040730767) (lf 3195139) (lf 1143993478645465104)) (node (node (lf 1351817) (lf 107761266884616) (lf 1351817) (lf 1351817)) (lf 761883) (lf 3195205) (lf 711654506521411612))) (node (node (node (lf 1543577607) (lf 1144008871808335916) (lf 1543577607) (lf 1543577607)) (node (lf 2056383) (lf 114362497499206) (lf 2056383) (lf 2056383)) (lf 15906709733) (lf 117653516083224)) (node (node (lf 11745353871) (lf 13422362688) (lf 11745353871) (lf 11745353871)) (lf 118210990497927) (lf 13724904574675183108148) (lf 963886881576763476)) (node (node (lf 1286173) (lf 13154607172) (lf 1286173) (lf 1286173)) (lf 5839167571) (lf 3457297) (lf 85766202163224)) (node (node (lf 59926403964965) (lf 135249326424076) (lf 59926403964965) (lf 59926403964965)) (lf 794717) (lf 3490139) (lf 1144000075715215388))) (node (node (node (lf 13355901063) (lf 11677466670) (lf 13355901063) (lf 13355901063)) (node (lf 12684992669) (lf 17181769832) (lf 12684992669) (lf 12684992669)) (lf 7986798631) (lf 89620801388574)) (node (node (lf 97316511015049) (lf 123158724870216) (lf 97316511015049) (lf 97316511015049)) (lf 44535120437257) (lf 17114783959) (lf 1144037461594194016)) (node (node (lf 999903581552459926) (lf 1130494776941264932) (lf 999903581552459926) (lf 999903581552459926)) (lf 121510330671253) (lf 3195173) (lf 954857684640038936)) (node (node (lf 26941189349391) (lf 90169885884436) (lf 26941189349391) (lf 26941189349391)) (lf 6376054815) (lf 3309929) (lf 116558702215196)))) (node (node (node (node (lf 1204357) (lf 1008893184392478750) (lf 1204357) (lf 1204357)) (node (lf 35737416622097) (lf 96768029491236) (lf 35737416622097) (lf 35737416622097)) (lf 876645) (lf 3441021)) (node (node (lf 9887652990688889487364) (lf 123151745286196) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 1441187619047702576) (lf 1908965) (lf 11677491246)) (node (node (lf 954848892909928580) (lf 1130494775330652172) (lf 954848892909928580) (lf 954848892909928580)) (lf 14027366541) (lf 1720444884026638398) (lf 86871082516496)) (node (node (lf 11879637157) (lf 1130538759688732742) (lf 11879637157) (lf 11879637157)) (lf 1108007568553853078) (lf 3391803) (lf 954873077803057176))) (node (node (node (lf 4630814725) (lf 9371954882630858309662) (lf 4630814725) (lf 4630814725)) (node (lf 11437260579116744491030) (lf 11811881008) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1925283) (lf 9664225296)) (node (node (lf 9961448974183116652550) (lf 123151745286198) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 15369576645) (lf 17114718439) (lf 116553870237760)) (node (node (lf 48929945346057) (lf 1130537656418992142) (lf 48929945346057) (lf 48929945346057)) (lf 122059750949006) (lf 3416479) (lf 7896107262643771342864)) (node (node (lf 1908913) (lf 135249057988616) (lf 1908913) (lf 1908913)) (lf 1827037) (lf 3260743) (lf 86871887822876))) (node (node (node (lf 2617368583) (lf 123156845821996) (lf 2617368583) (lf 2617368583)) (node (lf 9224227824150015983770) (lf 130855172161606) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16443547845) (lf 1335320)) (node (node (lf 26939175854093) (lf 1144030862041055296) (lf 26939175854093) (lf 26939175854093)) (lf 1646665) (lf 2023543) (lf 14228414548)) (node (node (lf 103914386137229) (lf 720923) (lf 103914386137229) (lf 103914386137229)) (lf 16309215443) (lf 3375389) (lf 1008892084880637976)) (node (node (lf 59927477723173) (lf 90169483231246) (lf 59927477723173) (lf 59927477723173)) (lf 761885) (lf 3408225) (lf 10469425180))) (node (node (node (lf 40133852274697) (lf 109962840309806) (lf 40133852274697) (lf 40133852274697)) (node (lf 4362592303) (lf 17181818990) (lf 4362592303) (lf 4362592303)) (lf 15638257863) (lf 1008895937332641822)) (node (node (lf 7674638247921714299016) (lf 139652204838996) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 57730333810761) (lf 2105591) (lf 79168327057424)) (node (node (lf 319523) (lf 1130534359360454692) (lf 319523) (lf 319523)) (lf 1098999269653364884) (lf 3162407) (lf 11677319192)) (node (node (lf 25841409253391) (lf 114359142055956) (lf 25841409253391) (lf 25841409253391)) (lf 1827031) (lf 3211631) (lf 9371909845535072895004)))) (node (node (node (node (lf 1204363) (lf 954849988058808350) (lf 1204363) (lf 1204363)) (node (lf 11879702673) (lf 17181212708) (lf 11879702673) (lf 11879702673)) (lf 876611) (lf 3383707)) (node (node (lf 9731940485) (lf 1008916274136809524) (lf 9731940485) (lf 9731940485)) (lf 581699) (lf 16040943787) (lf 123151745310772)) (node (node (lf 1237015) (lf 137998105247756) (lf 1237015) (lf 1237015)) (lf 129757137731780) (lf 140204310388927) (lf 7822203192758487072784)) (node (node (lf 1450151) (lf 138004547862616) (lf 1450151) (lf 1450151)) (lf 53332287348761) (lf 3350935) (lf 14227767320))) (node (node (node (lf 10000375941) (lf 954857684640104492) (lf 10000375941) (lf 10000375941)) (node (lf 516147) (lf 135251742343216) (lf 516147) (lf 516147)) (lf 7315726437) (lf 10939170840)) (node (node (lf 9731956871) (lf 14227767350) (lf 9731956871) (lf 9731956871)) (lf 14295801989) (lf 7852679219) (lf 548928)) (node (node (lf 1261056275853262856) (lf 1130512368188047382) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 1712209) (lf 3211529) (lf 117657408552976)) (node (node (lf 3154485291) (lf 8560172030501967134728) (lf 3154485291) (lf 3154485291)) (lf 1827027) (lf 3293515) (lf 7895990175650529263644))) (node (node (node (lf 4765048839) (lf 95661807026222) (lf 4765048839) (lf 4765048839)) (node (lf 4362575901) (lf 135253889826896) (lf 4362575901) (lf 4362575901)) (lf 7449944167) (lf 89620667088924)) (node (node (lf 44533509398543) (lf 15033172032) (lf 44533509398543) (lf 44533509398543)) (lf 48933703852103) (lf 69826975162423) (lf 1008923975214694486)) (node (node (lf 990895282651873420) (lf 16846225512) (lf 990895282651873420) (lf 990895282651873420)) (lf 48933972254741) (lf 3522845) (lf 86865713807384)) (node (node (lf 130303739076749) (lf 108861181181966) (lf 130303739076749) (lf 130303739076749)) (lf 1810645) (lf 3539297) (lf 10469507100))) (node (node (node (lf 9740205143287027277830) (lf 116559910174766) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228309023) (lf 1153018272636338212) (lf 4228309023) (lf 4228309023)) (lf 16040911015) (lf 783720897659125804)) (node (node (lf 14161191059) (lf 1130480481410842632) (lf 14161191059) (lf 14161191059)) (lf 114912455614661) (lf 2105577) (lf 954842291477086224)) (node (node (lf 1368227) (lf 137999850078246) (lf 1368227) (lf 1368227)) (lf 65426915254355) (lf 3326247) (lf 139646432870424)) (node (node (lf 91277957943850287122169870) (lf 134150351650836) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1826975) (lf 3178869) (lf 6420241643651337650206)))) (node (node (node (node (lf 872488965) (lf 1144001175226941470) (lf 872488965) (lf 872488965)) (node (lf 133052920774802) (lf 114360350015526) (lf 133052920774802) (lf 133052920774802)) (lf 1925349) (lf 3539327)) (node (node (lf 95118293049477) (lf 14227767348) (lf 95118293049477) (lf 95118293049477)) (lf 1630403) (lf 15906726061) (lf 10939269174)) (node (node (lf 47832447049751) (lf 1130484879860072462) (lf 47832447049751) (lf 47832447049751)) (lf 129757137633420) (lf 9408965512754617893054) (lf 954842291477315600)) (node (node (lf 1908903) (lf 1130538762373087342) (lf 1908903) (lf 1908903)) (lf 53332287234073) (lf 3506497) (lf 15033171992))) (node (node (node (lf 13221666949) (lf 11543167020) (lf 13221666949) (lf 13221666949)) (node (lf 1564861) (lf 13154058308) (lf 1564861) (lf 1564861)) (lf 7852630117) (lf 109955995164696)) (node (node (lf 96217938911371) (lf 17046683702) (lf 96217938911371) (lf 96217938911371)) (lf 12027664485213765386246) (lf 16309182643) (lf 13423108168)) (node (node (lf 1286299) (lf 11811553307) (lf 1286299) (lf 1286299)) (lf 1712329) (lf 3195149) (lf 774704900767711256)) (node (node (lf 11745452171) (lf 81373255860236) (lf 11745452171) (lf 11745452171)) (lf 1728667) (lf 3490135) (lf 900805692213329948))) (node (node (node (lf 10134610055) (lf 11677384750) (lf 10134610055) (lf 10134610055)) (node (lf 499765) (lf 15972810840) (lf 499765) (lf 499765)) (lf 7986864231) (lf 10469531676)) (node (node (lf 44533509398537) (lf 116561655005256) (lf 44533509398537) (lf 44533509398537)) (lf 48933166964745) (lf 13798732086115580952630) (lf 1144031961552699459)) (node (node (lf 10551960982613777399830) (lf 16846340214) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 102762974726248130400632852) (lf 3473695) (lf 10603446296)) (node (node (lf 8707709976289488486540) (lf 130851414065166) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6510338135) (lf 3309923) (lf 109961632350236))) (node (node (node (lf 1006739467) (lf 123156980039726) (lf 1006739467) (lf 1006739467)) (node (lf 8523341855) (lf 1153049059767681072) (lf 8523341855) (lf 8523341855)) (lf 9076870068535266164902) (lf 954857684640227372)) (node (node (lf 29139004497941) (lf 1130511267736879112) (lf 29139004497941) (lf 29139004497941)) (lf 128107132035269) (lf 2056427) (lf 702640710196887568)) (node (node (lf 10773348923200854310916) (lf 1130512371275055172) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 65426781003799) (lf 3211569) (lf 442392)) (node (node (lf 131403384971407) (lf 90170020102166) (lf 131403384971407) (lf 131403384971407)) (lf 1585320401457348688) (lf 3252619) (lf 8264925058224903012382))))))
set_option maxRecDepth 524288 in
private def p16868 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x54a0acc13f02b1060e0ba8182859b0a7c166421f82f6087a0b5c14102d505960a081648bdf099454e45ab87ea17ba1c2c4790709165e27d8a108b2b01a456541e185d228720c4c45d02de2ce40c441dd83ba09040f0440f8952103c24041f988b616ac0fc8b0a8aab155411e85d50b2915de2cb85768b570a5c2d582c306ea04a2578c16f03d62bc21dbc45b076d147e1f8851e8a4b116c2924a1d805a28745608b1a96732b7c2424b0d87b62c3258dc29508762c6a59ac049090a2cac59a4b3395620a221b3c29716650d8e1b3836285530a541544b3782de0622160c45b05812cd6010813100e92cce1bd82c2949f05bc5274b3188ba0dca597c45709052cb606c8072960f10e4585453d8a7a2c1c2414b2b960e14f22f7c4b10a3d0e1614f8067070a0b322edc4a9083617bc30385da964f09cc491c3e1124517c62ff85f08b1b185c2c6823c86e705bc59342bf852e0afa1b8c37107620dca15dc29d05752ca61ec8152893b124c24e44e189c210d2302c04b164917ee30385db083501e630285fa80ef01dc000807895e70a5401282a88b4f11a456844df8aa2156a26ecaf30b4d104e26f841309b92c9e0f48186964b0a5c232837905852c8e14283f902cd17a62f48576876f0edc2bb442b885612ca590c43709092c7e52685e0949f07ac0c343b78b2e16cc160438f853e0bec527438d871a0edc1c74b1d86920e2a58dc3570551113e14e844e80a708b402945e98b2e17a42404b199616012c2f380750a77172c29d405382de014a58bc5730a8b17fc2a2400f801e002c092405388ba014c0c4412789ce049a58ac13d07c209fc2868a8f02bd2b361f782c5070d20d61418acc825709641318834824f04ac0098126962729cc50b822513f52c4613883e313992c3e079810c961b005c0498aa29617116c2424b09836e07da1b1c3630781107e060801c831b0a040c6441d883a107c2594b078b2e17a2582c44b157d2c0e02b84850a4b14942f0417f82da00a40e8817e9603020c0644aad87de0f02205c141155a0f02204c40b075e102230dc2330c36162e301858a82d30a040b44157827e055a57fc3ed080d13061a584c0837b05e40de801c95a3012c56845258a4a16ac1604afd88d20b0614b82c095f707f428984b295f30a5c02b82c28bf317cc2fc4af78ade14d257ac0730acf159c579c6070a6d16062ff858095e3120c0c38adf8ade17822dcca4d0b712b4614b82c100e62b0e2d586050a690d6e1ad860f0b7b180c2de4a4f806a0aea25dc43509fa12ec1e0460b84de0a2a297c60b0a5e173c1fe42a7852a0a9a15ec2970579293630285aa948f0ed418c4a2d82da05fa25cc4fd097115a62a08568943f0fac20344b989720f0250ec43b05d21212087c0f3021d28461fc82850a3927364e683fc93bf0f5c156831893b304f413b811902bd07ee13781fa93af09641e383df13ab0ffc4e6c28f0a53174c2ea859e82cf05040b3411582760ff41ac814a8223044400781148a4f0024294852692470ffc2e0c50f0a9718542e6452d8c06152a28fc28300d90d9621e817e86c30d841b283c088e3115c243445587ae0c721c1c03f022507ee12c828e83f318142f0419b8a5a17041d0418f8386086a036c4fb0a3d001606c8047009201140218005033627345008a0303f22b2a002c0d901b601b4024804b008a010c0028001148e275c5158a1d03f205dc0c6845508ee11c40c78a4f1496284421e8ac3090a2b7c2f185290ace05fc0e8830d1499066e06d8049008a066c50f832513a1066e06c80db008a010c565819b145a07e44ec419b80862b2c23e829f01b20124022819b13aa0bdc16683ef07060c94491892106160f020cdc043159601b40228ad103f607e40cd89df15862772568c0d901b6012c0228ad095df0a740ba804100392bb61a483c095d7109c20e833f05752ba61eb83c095cf2b9424245ed8c0a17b2190c32107060f02572c5e315c7181c2b34ae1807a044a043c145010d2b5e2f985c08ac70c9419182068a67158c1ff85330bad156656b85589437129410349d593aa28a40fc8a1a88f713ec0c6847708f6147a56fca3b1596286a56ec177031929ee1628a7a95b703cc0924ad9837608541034ad78c2e173256ac10b02120072569c3d706d92b4651689d3064a28aa567c33f145905a61fb8141018e05a2566c4fb07ea12c428e4acb82ee11f40c645418bfe1502561c45715852b2630385a6958f15442e745798c1a15e2562ca950b9d16fe2ea85be8b5316a42e5856c8a630f6c2984ac3800e000421d82a7090a2b062d386070bc52afe24a84a2957b1614301860e957706ec1024ab98526184255bc17902f6093a55ac26d153d2ace552828c9563166c2a8c60d0aa12abe552828a955b03e40b345838c1a160a555c2a107812aa607d84c306dd2a9e09d83cf02952a9654a859a9547044c0a94aa184de09b442c4a9f843a08ca54ec3cf0a05113e22782ba8adf18142b745a18a6616822ecc5250bb2106a2bec5f50af915ee30b857a953703cc00e4a99828205a254bc34906dd2a56306860a95271664548c6170ab12a3e30e85618baa158230ac6170c292a3630a86170b3114c609f80a504ce055a149c5310aa9055609f815485230a4c11a8290880704ec1e482570295100609e83e304e2057a1d1c40307461002545c26d0521) (ReplayFast.packedGroup 6 0x2a725e3c02f167d2d5e02b8b56816b085c05a45bf879616fa561c267158511361fb8bc68073113401c4bb3853e2eca2efc0690bbd2f561f48bcf02be133c08b838a97a705540ab808315a92f46085815883db0fa43048613152218542d08161085607b40fd4bcf84fe14325e6c3cb020209940a5454987ca15225e5c25504220a225e4c5e3173d2f1e14080c702d52f161f083fc95972b2c18c491787be0f241fe4915922e24541e04bc387ce046c0af4bc187ee02ec54c454b87fa152c286451b87f20a1428d4b01879e053254ec34106391386270833289cb0f6c0ab44e19602018c19641d789ca13820c1c285153900e601c81d70305181e024860688ef2b2423b4aa395460fbc224838f15db0f5c57645dd88920be403482bb0bba2efe1eb8aac977b08940c04bbb887a2c2a183c2ad060d2ce659c818697730cfc19742a7888a00bc15345a9805e111451642a7854e16a451646ff97721bbc08086fe9773041c08186ec976f034c039449781be125a5dac43b054d0d962348364958b2b1428244ab8be212aa2eac1310ba92ece0a1814502ee01a400e4af595ea28b25d8c13f076a0514053803b062d2ebe1f48160975b0f3c132850497572a4c1464b4585e610f45a24ba9969615fe2bf8212967b0b6c59e4ba789ce0e1a161c12f06f60b0a58ccb1916952d46211842f09452afe5788b50888f111c55f4ba58e321ca4389c20b0e2515a62b4808e96e700f45b944978096125a5d1c0570b952c3e01f8b0e95cb2b945cf4ba18a76179c5cfc45909090016002817e973b01fc067808e8a7b012c21b82e108b614f2002c56d0a7600125cdc2a709ba01ca2bfcae30afd2df61f18b7c973301245274b9784e20a325cac2fb05f206d20cdc37903362c925c9c3c7156614125c8c58b0b392e3e27f83c0971b0f6404183c10486055a5c5c3c916b52e26090812300392e1e1f0813b0792164a5c2c1bf040d2e0e1e48b7697030f245bb8ac707f92dfe1e48b77158e0ffa5bec16116f715641fe4b7987de0cd258ac34907de0b145668389099e045c58a4b7784c202340a6418b87c20f8c40f40b5848208fc0c580b496eb0d0c18c4b7388a2060a5b8c28316df139c1f8851a96db139c2d54b6b8962148a0eac1b703a92b6e546850c8c1f026c0a9435f86be183a215c27f07d2143a212c425085512f60328ada81eb12f407a4a1b8152286a2c4c52b0b1208ba5b4c21d098a2af21afc5bd06bd2d9e139850c8b7f097c2628502870316fc1c04aaf955e140a5b2caa50a092af612f8abd0a052d8e2c5855c816b02d41014b61893214125afc34907112d7613f850d151e05825adc0ff02952af655e822a8a93136428641338a9204ca2dfc5bf0c392b0e04c81568a9315442a442c380920b7c234807515860b0a551c2fd154501c602280d300e12a6e02f8a9a96b303cc5774b5788d2061a5aacb3101b22bd207ac0f5043d080603082008b1f10f401185370a6a2b8c2b7816d0302181c12d81b70b1d2d4e01180d915ea2d2a002c075000a01da2c7c45d0092181c59b821d04ea07dc2be858e96a3117430b4b4f88ba12125a3c453168d11de2228476969b0fcc54c4b4b887a2cc224bc45b05c2008c21e853c8383125c0e040af8a7602ba597c43d165d2b9e21e845715ce2cc25a4c0f302252d1e02082ba968b007c22b80db0a7b14f40394b4383e6181a227c03f089d2d062218b30949f118c52745078c26141a59fc445054d2cf6230801f01b62b4259dc2d9090515160278544966300a40e48a2c8a8b01fc0678544875f0ebc1c54aad86922ab2594c2e9088a28b42d482a896372b9c0b6419b833616ba58cc43d15cd2c5e1f78332960f2b8c2f1848095ff00bc21e8afd8906178c56482a68c2f10f4242460388ba180a23bc02f05520d4c089436788ba185a152c52b0b1208ca016c02d05490806100847715b9015602a83668b730ff42c985ce87770eec197433b942216e419d42a586ae0a9230bc6170c192bc62f08adf949a2842300c3f9153102be2f3848680130024057454583d21802244c3db02a500262a28008890f122420684869597112c18e444f86d2113a551c05d0bb92a761fc816a8c2f2b7c301460d809e2cc2303c45d030d180e21d84828bff01442ff4601815e2c5c0c345ff942211a40f485b30aee061a2fac437090117ce1fb82851531177e23e82cc8bbb11bc1664115879204522eac2e11631174e09f8aa28b97117457845c988ba121a23dc17708f5168e16e8b0686cb01241b9416d82da0d920a5c13b0295057609e815c82c304f40b0418182da06020a6c13b0299052609d8148854b0a5415242ab852a0aaa0afc13d02bd0b0e14b82c2830f05bc0c345578b46155a2dac5d50b69171e2ea85d28a9b17542a645918b9616422d8c5cb0b61151e2fa85468b0b180c2c245938c1a164a295c60d0a5516de30b85b68b0f185c2c345c58be61802184c5ff061116ee2ff85ba8a7f181c29f441b8bbe106a2e1c5dd08350eb62e483ac8b6f170c1d645b58b8e0eb22c9c5c507590c262da83088b2316dc184423d8b2208f22c7c593047914ae2c7823c801314ac0044a1d827e2ca21eac3d515fd181616f8604831b05dc0c644c189fa13020bfc44102fd284602b8afc838305e40e0451989f6146228dc4fb0a35147627d851c82a304fc0a84153827e)) (q (ReplayFast.packedGroup 6 0xa442cd8a950b3218545488273114e22ec2df8c3111da0d241d5885310590eae37286e105020fcc1a483db184a059c54c8b8d15aa2e24050815283e3235c6018c3311ae300c09982910b32166c54a87eb0c2a09cc09f88a710fe22ec12985bf043a30c447683f306920f640d781f1099e13e41c384cb09920b245c78bb083e318541d581f08fd7300c13988a710fe20b41298bf88bdb0964282451f89c60d3c1c344bb87b22ab20f2c1e5045d11e623c84ba88f715742c581fe842b06dc12d852a83ff08742f6400d801a005c08941d38af214ac11081d2830b2ff45ad413383fe04cc23d87eb0962061428f880f04b20a342cc8a91105a22ec5b188f0830b0854447881b115e12c413b821d0506147c55d88d1030a2d8c08f855d0b1608ba3f5c1ff02662b6423dc7f108f6229a3becc53154d11ee62b877d0522166c2a8847a8efb1e241e7877d16b51eb600c801501911e862738b1c8efb15442cd877d1516235a3bec85d03f622ba25fc49903b906e613a821d0aa904ce0dc877d0fe605a441788d9115222f43d08271079e097407f811916b604cc2a785511522166c0ae80d30511087e25f8351043d1df60ff81b90f5a085461987f1105a09fc453825d0fd61df41468a93189d1fae12e8c1b01b21faa429c3ef17a9202613f8c488fd71e246268ab48453087411447e584e630fa3bec8870f9a22bc3be82730f711f0e5f3850e8f730f3c55847ad82d206e2283ca910c2a286a269c4c50796040c55e447b84ba30ec3cf430789220c1a0dcc8f510fe134c46b847b041e06e43e1880904ae2fe20dcc8d7041e134c23d81ff04a606e45fc87ac837311ec0e18253041e148c619828f03721662269c4d30a0d192e55385ef01f62fea283c85310ca21743dc82571572300c43a44d38a0e134c3f988a911b2095c10782890b3615441e78b5b0f41134e29188d70a0e05041078c33041e0a442cc86150b362a544b281ff038606e43e187cd0b7e15243f28bbf0fd506e612b88a712c206b40cb81a3035e26c45138a1714ce05bc024845d004610f4516856515c615bc2f18b37090a08740f8806f0b1a134c32581b895732f6c55c85be97cf09945f34ab195622d6a62bcc0311ad315608e861a987703fc5534b9197221662618c8f50a9223c260dc81b111e22bc3c48c1b01fe156c2a8814891032efc08845078a0e217413c888097f7130c54b47699876154a0ffc7f1114e1da42a8859b17e20a4446b408583fe021230dc27909b2186c2a444c1899213025c8ca91175d2ad607f813290f721ec55a4769879e1da243dcb91051121d64328875110230c45fd8289098616642cd86150aa21524553887b07ae03ec54b4c53844a17ba5edc25d079a041c0a54bd98b36305250dc27f14351da65ad8bd90ed12d8e13b8bda87cf15440a54233823e0f9c1198b6302bd30c64328bfb0f722194618828898a3132c21a446d879e09942368b00989f1e7c60d88f4989b206c3c48119115d312e1f4827f02bd2ebe13f8bae98930a345498c1a988f2fc46194c45867e0fcc16280c7065d310e1fc80c7089a12c42d5833586660cd419f8384988306fc04980868a03071c2804bf197e2235a569c2ad15a530fe5f3850e83830d241eb82ad06d5021604281c0987b0d441e04c3b8a5a04d25fccbf9187309cc1474c3780be04920f8c2750c2a161c0f8858c986b0fcc0b54c338a4628e2618caa50bdd30be1eb83168a0f09d413e88bc88db155c283446b88d611b2558cab1051930ae1e68c2a985b0f3412b8c2b8202052a5fcca9317f130a61328aa6984f0cac1c64bf380b62fca612c16700be2a62611c0c502c911b6236806c98430b141964c1f8aa22c02547c03100f90cb61f7832c8bb30f9c13f8549023e2a3a099c26502662a9a0dcc1b90bb1307605281d88bdb046411945eb8bda17aa60dc3e913b130660528c1787b60c7260ac26d051901861fc828500c1142e12c850287570eac28641f183e2142a609c08d1385304626785aa97cf2f9c30f4a8f951e057a607c3b1063d30362a882111817166c1474a1b8856286c5d74c0995722c0256cc4b115b12fe61f48bf8980b20b4055887e883f02940a840c5818a107a11dcc05051108c61e7850483e308ec0f88230980f09ec0b04c01879e0994603814a8187030c6004be5815609ec5f24c07957217ba602ca9302b91ffe549828e8c032a4c0b0447b84de09c43ff406188f601843004c03841e21fa600c0bf00392ffe0b3840b025115362a6859e97631b84372843495b30a0c0638ad88a3f139c28f43b5876a2ec418e480f84e209b44074bfb84de2fea5fecab105212fee136885c97f302ac0b04bf7975627625fac3f50a312fce02c818297e308444274bef87f20a140364bed841e07ea5eec3d717b92f4e1ec8bd297d70cfc18d4be984da2aca5f3c5a105192f961f3816097c70cfc4ef4be1867e0c725efc0a915312f76156831697b7047c1f3815e97b30f3c5bb4371855a0dc25d9c2c507192c8622e8b20971b04fc5c64b9384b22e4a002c02900092ca60178b289677116c59d436785ca0d9a586c00d161917765d985dc97af10e45cf4bbd88862ef2389c20f0e252d761f48b5c96b709745ad4b4380922d0a59fc029167d0dce027837286130a641844591853216425e7c3e9179d152613c8548960309945804a9d87a6) (ReplayFast.packedGroup 6 0x109c210843117610f4614e82a107a217241b684c301f630022e4c29d054228021abc08918122eb21aac35506ae3002236c29d05420f5c1b58c2f0632130c24c808908d908ce220823283c311640f0404b8096008c57a437b86f628141be8a5086f70dec1bc8a0c88e3110455d42a9805e0aa2228c26515662eb2203c4070a450ede0248aae833707ac303419580a20b02057c5e90c1901060d38041032a02bc238847d158a066c1db899512090ede17682e91205066e47f898305ea2602057c3b7033601040ca8957004a14942434077815e01da1dbc949076e01040ba845088e30edc4a6445188a6253427f84fd053e214a19ec0df06790ede0d388fb165a2dea01ec03d1691010649e80410337069c47d404196f601040cd82e100920eda0cdc0410ade17842b88ac916f611440cd82a30b92264458d82f308e11146493819b833613f422884cd06a624b421d82ed15e524b64c085c985ea1722493cb39086e121c17a8479861a265a0cdc45d161901060248b7b0346010417a82ed05c225ec5278b1a80832dec020819b124e17220cdc025033501065bd804108f224b4493c04903462dec02089430bc2293c3068985124e0cac56f897e925b2dec0208479004a14962f18ac9176911e64c38b4e833710ec27e8451099a0d4c1548ac1169d01060d1894300922dec0d48a4f0082066c4c980df0092293c306892d08a60a7422e8b3709fe09341dc83b302ea24bc4cf8479131a02bc5458077123600e44cd8b210bc2293450d811d1272017c292492f8092293c306892d158a133c029847f1272018c292891b015e2a2a292c0490072020c4cd8aef164203cc2f389350a760084039419b96f6121c5bd804900821494562847308ea1834494898f1312014c06f8937015e017c0248a8b00e6244c010808316b224ca020c049149e2dec3068ac50082179c29d8a8b033611d44978327125124be5bd80490a4a01020cdc30f123501060248a4f158a114c14e8b7b0352068c27f824d07720ecc0ba804108e611e44c689990b4613ac4ce404196420124527860d158a066c23a8041123f0c34534419b861a266a020cbd7158a0104024847f15d60c9c1a9892f06d2247c55e89290262066a5bdc1a912ad2ce622e8480965b0b8424382e10096149200fc01f01b601ca58dc98b1302266423a8ac4932b0bac4ca4b0d930e1202581c4e9070d2be657c82d305ba260257cc98b05d225fa56dca11131d2b1627f84fd02ea0a7422984349587116c22e8974957b25dc4bd860d1255261e21d8439130d2aee0e58a2c956b013c0f48aaf88ba2ce2553c27104a60874144822f0b31282613883e313a9045608a85ee8a8304046148ac7141108ce0e5823286e70dcc5ce85410ae52a2e00f8b2c9507008c0394a1b88d22be2201cb33080528261c8891687cb09cc1f28adb10b928061e8836a93ff1e5c3cf839b0f2527761eb836a93a7046413b870c89bf30a426f815e93a3087462a435f8b7e13141af46f984ba052a198c6f90661273e09f8b0c937b00ac5de48c184ba2e2a0fcc05703f1103e22b840e8f0726f4460839d0f0526f61cf839b0f0907b613781ec8b830f842e083fc936b26d417289bc934b098c281426184c205324d0c25916210946128850491b32b141fe48c987c20f8c1ef882a917b0f1c1fe46e581561b92457c271178522a60558c0687130fbc1c4488f80ce0b322acc55907fd214e23e84348e5f0f8c2a785511522173c0b080d707fd1be658b82cc8deb1be437a83970e5d159e4298566910f0f844ea487b8a520a420edc17503b51be61cf86f8826f01bc09b487585da2a0a2b3c5670de9219612b814c83b705e40ed485d84b230e2429c39f07361bda37cc3950df120be3f4839d0ea5206e40d8785072e232240dc39d07221e1a3fec2730e111fe61f0827304b227322a5c3e10a950c5e1ed83168fef09645cb4097812e00721c2c3f517de0a141c281668fe708fc03645598ab2057a386c3e316f6057a383c7070ff21ff4106870c8e13096455744e581361392383c7090fee083c38347098416084438447eb87c60582396c3e304e20ffc2ac81608dcb09ec5be4567873a1cb228dc3d9158508be13d813d045d13262648c508a3302741a18454897f02ec2f9423184ca154454a8b010462022425f422f9522161c2c6815d03de08ba0f8c21d042903d607a824e826704cc0f8883518ad11ee13b847a846701d42b38a2c826707c441a81f1026608cc602851b1176032c51b89d307ea005c28c8a03040208b450c423383e220d4119451b83e2139c09988bb11e21b9408f882c846704cc0f88233032e068c0d781ad0196086c0e188bb0f3e301428d87eb0656005c3f9811910591fce4ff8a09134a28345008a0508b210f40378b028fd727844e889cf13ba26842338023087a01bc58d451b89ce1faa00bc017186d08ce0f88bf5026607c426784e7114e22ec416823311e104ce099851b0a622fc228dc1f1050a0fe40b3851b022e1b9626786e48fd7133c3cf88bb11e20474372c8bb11ae096446b88a704da21ea00bc01700260322119c21d04ee08ca20fc267083d027e1ec8267013e2f4227cc3f316390eae129822a83e323d446b81f102660eac45388bb04a6305410e859b0b06229c1298c470376099c052841f03b203ec0be82268757235c0f881330412))) (q (q (ReplayFast.packedGroup 6 0xf8c47b809b0e4a083c05588a90abe15f41a08531107d23de42f853111ee026c39248f7916220fc12a83d311760f8c138821111ee22fc1478599152218540b0815f08da143c05484a507a622ec45887f90d860df419b8b17117123de41f88b1042209541e988bb07c609c414785991522058405484b107ea236619983370d8523461a488b691370e5c1fe47b987ee19de54c8c250861181e1ef848482430d44090838a8a9b0e5c48b44e187922f121a0c1b704f607dc252815b0386032c0f188b1043615340b083dd07c622ec4e1834109c1153654885991795098612c8b65051d023612b808d181a0982297c3e1078a14bc2df4389858a0e2207ac2830376099c09f80f5083d0dbe2a88a950c950dae1b78b0f06d504e609c854d0519181612987b881eb13ec07a85aa8bf705a442f45f58aa22a546148aa90a05163e25784ad0765007e173801e853b009417380491735023e0e6808e806f020c01b829c8ac72a6411f815689bb01145db44b98c1a2bdc0384495892a11d41d9436189720d8426644c994ae278406a89ae890b0f141fe42b18562028418c43d586820f52240cb01175a022424c8a9c88f301d45958bd6853b0a7454d4459853a132221ac29d1845031614e80c481870a740614431853a2f4a0ebc29d03ad101e14e8b8887730a7456a41bd853a06f21d9c29d0869007614e801c871f01242c7804286f3017417d82cd177e0e3a1afc0d515a101de06f8076868f0d1c21889a8868f0bac16f8a3a85bb0f1c1f088d884970d1c0c7c3cb06bd03ae1e9852280831f8444d8ab911c1007e59f84dd003d00c64ab8485031e08240208927006201ac0da404380922a0a018c485031e101c4938965006224bc02182dd0646242a021c04109e613bc4a4892f05ba010c48e8979126e25ca021c323129208241258247040a010422c84810bc6010c571856312cd010e22c824b0412090c02081d900ba252419185e30bc22b8c2b7860d01d624340218379169628b448d8001149d0de60b7804112de25c40f58493096a19dc2fd40eb80820c340758b31064a249216ec05d11a103ae1dc83b3077a24541748910808701044b68b4b11a22462018c18f090a101c4b2803109e6252423c8af91586010402189690902178c5718b4b061e244a021caf9006a2b0c104804107720ecc1de82dd12d612042f185e115c615bc5a58abd122a016449a4031831e1214203892712ca13cc277894912721784526803115b625e2018c92f008224e42f185e115c615bc021896912ea2d2c3068913125203ac018892c808729340218adf12ed010e0208379164a286c021896711a2158e5a5890e890b063c104840712ca0104277819d0ac6121447e8909120210f422c84791616240c2f08379149a0af2242c407031e08242b184850be9158e12582470ac616522fac96509de010449d895f129a254c21e8605163e2e7a23cc4791201121617a82e1131511e616e8902831f250c4b284071266256449e818f08f206b4242447988ba0bd417082ed13162604191899908f22d0c192892a88f315bc2f085f508f1121622e890305d223fc2428ae30bc617d41868906890b0c34483817f061e23da0c7c45d090a178c2f085e715c615bc29d818f035a23ea0c7c0490046181c541816d03c6032c0c7493d832e24f24acc4f31291101e203896492af249c4ab4215842a166a203c3b9076613ec2034949808210f421c897092732d3c242845912f124de5a5845d160d242e020893b12b2255c573890a921b010449b890d12d924de0e581c9123124d6071807c9267010449d492f841201040da492d80b201f2493c4f712c924360e6890c855300bc5648ae3055213140c04905963e168a468c0eb151d232e067881a8e5f09c412b83c9029a15443978c0a903707245d44097853a024404b47899036232c46883930f111fe61e387f88a530f245e283eb8a520faa457c2530519214e1048206885b0fcc14f4421958e30aa1f5c2570b910c5e04c81d885430f2c1a3810306bd0a7e05c83ea853b0a8414f842d08420a7418b46d5817217ca369c8af15262e5a366c3c713a51b1e1e4825714111b0e1e3825914111a66294828c8cc30f6c04d81588c1f0f6c30742d585aa26b21e8c25918290c5e19f83d1062d17a62e78a950b7d11b61f08b6687a70f4c1a08a1e88130c9c20443d18a62128a14fc6c308da0a7c16e85e9053a0f44520429f853a17a414f8a3a8bd311b416882e9053e0f4452545bd88b61202236c46d07a2296a236c29d08da0b4c51f455988ae17d2236c29f149110c616889a6884f28fc52482d5135510161f182770ab10a86150866087d70a0454c42a187d60a7414f8a3b05420f4452082dd147d0fae15083d107d60b441698a5a87d70a8414f83d114960ba452443d1853e0f4427b8a5287a30f4416884f714c50f4614e84f714890d560b881730a550a86150835507a21b3455c869886ab0f442de843107d610141aa86d2880b29542028a6287d716f4213835512a625441f58aaa884f1b4c1e8c3d1084e0a862de84310d860f3c2f483a307fe0d541ee83df07c20a8419f846c85430a7c15086c7174e1b522f4c6c3053a173c2a88a9516022eb4044849917d516f6361833f08620a7451e443188621b0a1aec5530b7a0d722e4c273051910c619b829d053e12441814427885a) (ReplayFast.packedGroup 6 0x7e0bb8a2702ea285c12c84290846004400a80eb047e03540f581f3147207ec4f1859b01ce039407489b1139229640248b45003e2cf45338a4514a60be415d84e507ae0b341b7865c81d72f040bb8a2704de078c0ba867101d6196c0f4853107a6197437082250fd503ae33881d907ea14740bc896512c605ec1278177144e05d450b896104de09640f18a3903f616642cd8a91152a03ac4f181ef0b1a055c28582210d3507660bb8a2703c610bc21484b30dd229bc0f581f3172207ea0abc3cf0cba099c04d815681d7056c0bb8a27002a00640548327065603240b08a5914a6032c07383e306760b6c4d840d581aa29bc06a81771446005400d80eb050a144453686a9045a049450540d581aa144c07540d581aa299c0d78175142e08fc0bc82e5038607640ed83150626291452c82a705c6298a172c175142e28e42178423094629ac0e581fd80a619f206ac175142e08fc217842301aa28e40fe84a314d6072c34141fd82ea285c0bc81c303b2076c18a8313148a296417282a681ab05d450b8177144e10bc21481fd09660a1428b8a75035a26c401184b709a6032c10d87ad0386278c0b680d50aca296456f832314a5134e0ba8a17087a012401184b7174201ca25bc2e105e6294c1918a58891300a42b48a2c81a3095c13883e30d8e0a3c0688600884f1a2406587ad0cde02ac5f28921177e1b5a201c25708050ebe1398886850f1a7c13a868685070824217842915f608641d78283050e145435a80150032032446c867085070a0c29143af8c921aca146c2570cca0a342cd8a950aa21df400a801b02ea04942138a1706920dbc27783ae83c309c40f044438aa2173c2a644278792166c2cf85510b8e2304580864501120f7c48b83ff072a0cdc4ef863c85570e5448b42a98cba0aa4155869a8813309c5f742ab95720f2432083c304da1a8a154c3d30cba1a5455c86c8844b095c2ad8a9104621664104828e842b12042cd4207881217ca101c25917d2140a0f0c3e302bd06d60088019014e195c3148c130cf5014e0bb8011002a006c0ba801900a60784053810d042a13cc27784f7040606d403e82cf040e27dc4f989e713f226fc2218ae51681081e10382110c42189c07f8622842b006c008810d02ea285c51c89fb091227220f0c05302ee004400d8175019604340f08a17144e28e44fd8207084e00ac0e481cb06a627245358313062a29645228445053a0aac4d885a50366038c2b78a670c1a278a0f0c05309e60784101ca3500a6006c008810d13d6109c1a98207128205d4507893f128619e42218225137a19542b585f9098e2d4425b82691466090455b81c7160209ac2aa41e18c6a0f4c33c865b04061924146859b0cba193c34d85511181014e0bb8011002a006c0ba81e1042a1ffc51c8a19146a283c27784f7088628dc0da8a3100fa0b3c5eb85e30bc20aa42b78a2900a62e5450181f91455085627a83d30d2a1a0433c86a70c92087410186e70d1218d460a893f042907360e684d28c6b09b4137866504061a1227ac42f084605d42518683048213d45c9826d01ea199227ac1750136134e4e081cb138511de2fd823709a510ce10e84d283c3108c21984cd09e613ac27a880f0c6a0b3c008801b02ea0ab43ff81e1150229e453b8a7f088a11dc5e4480f8136108c21984cd06a605d450e8369142e27245338a3914c629140e48b288a0f050428346e78d02082c344466584e209b4332420382ee05e414082028cf3094c12a86788c931a543538649101e19bc12988af043a1b4c08c88090b321b5c37384e7045e16ac344469387c2143a0f0c9fd14fa29fc54081e114f112161ce84848c630f1c384450789f60a1455b4427884e18c432044278a0e109c349481184de27323ffc6b50f4218b232dc68d0d06082c35a463787c622a2101c0b9040518d60bb8011002a05d427a86348c6318dc0838630884f03fc32d4347868e109a3d0c2110d051c361188bd88903154454a84808ca709b413786848c6b01f40da45fb8b7e15f655288ae8a0f040408186548913072410343c384ba2ac21a0c3f10f41081e33c863501fe194a0abc42f08460f6c244820702ae090c1b184a3063d09060e68a13039228ca0e6c1d1039a283a103c01100360f6c2e941df87de0b145dc415f9756057a0acc271041e1ffc45440f584e609bc45f86d510bd03b644488b101da217c13783d3117622bc2cd8a9501ea1c941a08b930b7e126445b83d906860c72076c0f50e4a22c40b480bd102209c4076823f0482222410b8207096222fc28381398b3222ba076c88901ea1c9405e88b102d22044138821703be03b445f877f0da62db445c40ed86820f4c45d88b101da01ac03d88b50efe0e7c45781390b3e03ec2e3815907862f12076c34101d9077e4588253111103d61a088b10afa0824107821110be20fc0dd80f504ce077c45f849907a622ec4588273172515f61e988bb078e22c412c857d10220fdc1a0813f07b617ec14782610b3e12642e3831d17c20cdc01888b50746275c1e0839b11a222e22fdc27304de22fc621885e8afb22c413883d311760d041e386c304c20cdc24c8c168abf0e54205c3390745046e08d83970e190d061a088110bf6078c1a0881107a622c435483db013614c4050821b0e26250c61983f9050a17cc20580c4868302241e988bb1162)) (q (ReplayFast.packedGroup 6 0x1dc0978a0d097a0ca40c68201153100ae010844f14e210e40158a1502ea2d1c1a981a3034e06445308a37135e289417a8049169e172c2f085e50bce29b42b78ad70a7618340fe89e1138e0cac01b82d906f60e82015c02f144a06744d78023032e28dc015802112ba257c5308045141a011c0978b5304660b42022c177007e03cc25e8065025200741f98363007e273c087402f805600842278a710872256c22e8029146e06b44d78023009229845a781890bc617842f38ae30ade14ec0b68181030e01d4110822304ea06dc09782a4805700bc5128029146e06b4015402f833a00ae06d89ae8043008451b802f01ae29940108a37008a298401589af05ea27e421e80d3166a2892069c02100e7065c51b404588ba065c512402f83462852015c02f0043008401581a71429008602289e101ae29944fc89af0042034c0718a5101b60c944d78a250092299452b80df00e614d42b7819b0539038e4d780d3144a035c53289f900420b84071840114ad038e07189f90042035c53285d514c1038e06b8a65086e247a069c02b011f064450a402b808a278406b8a6513f200ac047813114d2034c2f18ae316960c544e340d3935e299406980e314a1034e4d78a6501ca0cac0694131935e00a45128a65005611c457185e301c62944072861708ae080453640e585e60c9452b40e385c22eea047ca6505ca2b8c2f180e3011e0394528408f94d22994195808e81c700a4512843d12ba257c225830d14ae2cec528847d06f1034e5978a6c808b011450a8029144a034c534819d01c626ba072c43d0b79038e06b8a65008a28544fc802b08e215b429d84dd01b70bd453040d3808a285406b8a65087a0c540bd89c6811f1564536404581ae29944fc8045004e00844e389af032628940f4860d0ae615d42b785f10b6217840698a51032a0c3c52b4045808a26bc0c98045135e035c5328a2503d218342b885730aea15bc29f85f10b6217840698a51032a295c186830f14d2271c067807f011d034e06b8a6508a625744af837908ea103c536404581ae29944fc813101a60b3c022807194a20bdc03b8a56808b034c16780710a6a293402282c081a701c429a8a4d09722894069895d12be2d1c06d8a510a7a0654534830d14ad036e5df85de81af06bc51b819f144a00a4057c1a91429017616d835e80b300d45328057805206bc51b4035806a271c02b89af015e01640148a3701ca00ec22e843d0906178456f831714a1015e01a89c7062a29a422e843d12b6012401182f316420edc2f185e10bce2b8c2b7853b02da060459b8075039e071c10e8275047a162c54f812f14c100d6054802912b600d44d7804905e6036c5a2838e806b00a4017c1ad146d00a64ae895f0052294402b89af005e290c5518a6500ba27841958a6d03d600d406580e31036271a01ac02f1486015c4d7802914a200d419d40af85de298202ec057135e257c0148a5112ba00bc5218aa314ca017452b81e90c1a232c06b8573138e160418a8213039629a202ec057135e257c0148a5112ba00bc5218aa314ca117421e805d015e2782017c02f0392295a017c02f13c200a4528829d00ae26bc23181cd15fe06cc532429d865629b20e6c2e314c1072601789e100bb00a41928a50805f00bc0148a51009e07244e3805d01ae073452b405d83d200bc14e8a5706ce299402e82d70afe16a216bc1c30396111c534405d8052294402b89af05fa017423780a906610a760e489c7009e00a452881cd864629b4527857115c611c41898a68839311140bdc1c9019e01fc244405780ae290c16b8057148611140118049005229440bd89c7039a27841928a5701be0a720e6c0d303990b965a5847105a3271c18a8a6880af008c024805705a227840f484dd0a6e14d4571856f08e2061c534840d062a2cc44e342d180522944192832b14ae0b94536405794c20bc402b8a56839b00a45288445039a11c41688a6885af0bac53042d186260a7452b41cd809215942b6856f0a76293c26e8a6d05ce0c8c52b40578052294419289e1061e271c02b80d9864629b202bc4630a8900a606c802914860b44530402981b200a452b82d714c100a62348057041205f4186830f14d2271c0e6817f00520dcc2b289e10ade293c1938a6c81b303641c489ae81b3008c2148a570776271c06c85a68853008c200c0df0b4d0eee1878a4315be16945e3438983662afc532434b95e22cea19dc05d062f0bec03e42e581be010c57b8b98826304c453042d9826204bc4fc803714190b361a58ae885970e5c2e042b188862302153c27307c21f0a149c2571399052e12b85990b362a442a88401025a052a11fc4a501d508161ed82b083ff094c36941fd80922a2a090c3f30241065616c819483df03b43e741d384b6074a0edc2650c9507666128bfe82f700a45aa417984ee07fa0abc343177e0eec0a281430596025c00e82b7148d03ae1a18b1681d30d241c440e78d320ff206ac0eb01aa1ad4073868d041e18b2073c20902ea05e407380e90cb903ae35a80d501d608240ab823f04d6076c24c845082af03ac10483cf02ae12645d6861105261a6c5ad864e82af05e40bb8205028e0f4c008801b02ea0774044810d0d362c042ab86130bde130c5b58b1281d705e40ba82090cba099c60e40e98d52095c38640e784ce0c5a06ac20903f9) (ReplayFast.packedGroup 6 0x2bc328839f01a60e7435280e30d5d0096012850e81c70e741cf86bd07c20f1c14d829705320f442cc85b7058a252a069c3e1078e0a6c14c80e3027a09fc2c9861901a5038e1f083c705360a640718235047209e42db86090a06130c09781c10cd504be08786a081c70f8407185990c2a034e069850c81c7038c0878691115e1ab2087c3f306920f6409f810f152e05541b684cb04860d82087c3f30692042408580e5171a00a400c82c700e503961f9834907b204fc54c82470781038e33188af0cd102be05780d7078e0f8414d829901c5034e2678070815f197c07286eb0d6e0f4c05786e3021e034c33940af815e1b741e380cb052e139c2d5812f0b36167c54a85c70bda0e8c24c833706721a3c60c86c1041e086c53d412f97da1a3a057c13f07a61b641e9869709f602bc5df86ca818b2efc02a81450286251c05b80c481d702f4075410f87c604f414c829b078e16e2057c3cb015d039606b83df05360a641e380e3929e16e206fcae9069a010a06dc01f14390366291813281af0f4c37140d58be60cac1c240d3897e18ba062c2b70031030e1be8bce815f0a5414d85bf098a0d6a053c25716662d6a04bc29505360f34080835d1859023e5ee849906ae277a03bc0770a0901ee03d830680ef12645ee407589ce2b32039c3f316bd00f601e816a80e30f6409f8349159a00c4556406b85320a6c2c94069873a16fc0c786110752171c242405d841e275202cc255075d015e02b80590e92041c3c7405981fe040c3ed40578f7e1dcc0808894802300443dc40558022055a01bc011006d014e0088494809b00442c7404b802219da024c011012d011e0088458808b004421a40438022031201ec011018500e60088430806b00440eb40298022101a00fc0110771007600883b28033004400e401589ce2fba008c011002a14c402986b48023197435a801104ae00540ba8019051e166c118801500a5006600a80d50386014a008c01f002a00441368635036a1e843144011802a00d400880190cfa196434f827704f2199c35c86d500521ffc0538c12806b194c1434029802a10bc211801102ea006436a86250ffe029c25182411385007e35a80150cba070c0ba80d50462166c14840158052005410b86b5003e1a32017c09b07b60fdc05d85628053005410c86b5002a108c21784a3005619741328343041200a41e980890a4612fc332828f183e166a015c3430136305a014c31d07ae0f6c1544023823208ea00dc3e302b1005600a82590d69005600a83d30dc1005635a862d0412006c1fd86a900521ba401586c313ae19c436d828502d22dbc10d8023002900ae31683c70412006c147859b152a098424c833706721afc5ee86cf0b7e1a6a014c3c7051e166430a8549075e0f8436d83370672143c35f8025894a308200dc26d0d51005632e83d309f618b40ba80150cca089434d82a9051a109a00ac4fb002a006c0a08b2305520f5c55681288047099c09f852309f6141c1418ab680430f1c130400986920fbc1648b02800b013403f80088003035c5328005148600041748a608003035c5328487000a290c00089af004a035c2928a64800300040ce8a248003008450a81a5146e000452880230bfe2782011c0d714ca0014521843b004228540d28a37000229445d18a6d00460c9c52b402381ae29940028a4308760d2a000c021142a069451b802300022782011c0051486035c532843b06ce013c52b85cb01b100060108a15034a28dc06b8a6508ba0014521843b065629b42e5800115f9008606b8a650042178c0028603148500865648005178e290a002c005135e0084532802303422892011c02114ca00144d781b1035628dc0148a14804300bc50a8005135e00ac1808a5714c20b3c0118a5108b6008401c85e1149a01540ca8a0d13c200d45128177033200dc51b8b19138d00e60178a15087a00ac167802316162942017c021005e29c41b48b730a620442017c02b059e008c528845b14c200bc506890500a900be00289af005e064c512402f800a26bc015802101e600bc538843900b60b3c01181f914a100be1b48ae0804700144d7895d12be2a8c17d802b14c900160028a65015e008401f800514ca257c0118a510bba015c512402380462894002819f14c9008e010800514ca298416f8023089200fc4ae895f058628340178a57061e0bfc18689c7057629a41b1844102fe07442b2804b0ade032c0668b5713c2078c0b18016805f008c234805d00b22782002c039144a001452b808f007228940178a51032e125c51b400580560b3c010830f061a29844e38a69007a28540238004807b00e40c88a24807300ac167802108ba00e429b853515c62934156804305ee0c3c1868a6114a2271c534805502fe283401e8a14808700ac01c85390b760b3c52b8043142a068c19e8a36808700e429d85e708ba00ac16786168073012401582cf00d6008401c8a150046010c03a804514c2011e0978a0d01e600fc156830f0616174c087404594ae00d4264403980560b3c0d18a3703fa271c0ba8021007229a421b802b059e068c51b8ab513c200dc5068b210bc2293422e8a6105b20154038402f80d201cc01582f714ae00bc530847d059e082403b8177004200fc0978a0d01e612f400e818d15ba030c5c2402f80560bdc52b8a6108fa0b3c0108197146e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c416782c5159a298c5298075057e284415e8051144e11844f1820114dd01d62d885e709e213ac53385a314e501c60188963177d01b6000834907f601b403a852280db0fec1f7800100fa14c4038803106920fbc1fd8523024e2efc1eb8249048a0dac260806d0996013203ec3410a4501c61a4852309ce01c2032c70515721c8a02dc05b00ca0b4c16a406594960bb44d4405b9476290417089a680af010c02b402d828630f200bc75f073a2092000c017058a0fbc1fd85310002147c16781110a46298c4fd8a5300c6077c2528201144e28442d68ac9005a291415784cd14e60d6446688ef054e1f9a00bc0010a6204441fd852314c6005c4fd405782fe025400c40178326015a000c001058a0fbc2738b6d17662b3428f80f903be005c5f78043064e12b402682b303060c0a000c531022200042b389f1001f1bfc38086f701fe1c7a000c531032a028c273800116da14241f78375001e0e2c1c6834f0b2a0b2400e805b0326281c52a8a2114ba0c94191822d08ce276c52f8413092607cc25585fc80b71654088805713de27944f48325064608b44e589f503e62162007c19516da139c27d811107de005c007806513b629544f8805700fa0e1c07c812500b626ac1a380cd061e271203ec95100ce0c8403e8311135603344e24065801e2db400b8117032a0f1c273800109f6142408883ef06ea1e0c0c98aa100ae27bc4e58197070e27b407c805108ca2c9409285af0b66019402d85c50aee27a44d184db08260d9425a84050321065e4988067064201f418889a3019a26fa051c4e70be603045f780d51646028c01441958672226446f88c708ee1e4a051c0a3095e139c1f7851f070e013400e82b9181d064e1fd839f13fd00e61ed8038832318c440a418f841e1dba0c6c2730d310076250849f003905fe0bf8018831309cc45741878b7e1e620c1c48b091a00720c0c39f073a238201ec281007901a6081806881c70d2402380e3056a27720bfc1bd010d0176129805c82f7094c60a417784b20eba0bac39d01cd044e162830480270f8c29986368017004c005811282c70e74475414d84ba0532080c499181d01ce27d83f915d20d34166828500e503de2c8810081bb13b4247804d17dd025e07b8382800b00143cd4023895217c40a7400591a6008c0088005012e096447980dd1051008e0b4800590fa234c39b801102c6001446980230e6d001639b88d3002200140b1c21517d9001600883d50fd9000e0018004829f000c2e141018006106a02cc0030a4d008e12c882910fa09ec055820f004607ba010c0ff02022272008c8f10f36234c12c873702c6053c00883370672238c1fb8059109a008443e80c718860ccc47984a501af0f843f24021842209bc5f680210b36126454a8bdd11d616fc4514059883e05ac07d88eb00d2228a008c8d3029e004439b83c7042201644798c430e6e08440e1821b10fa2fb42cf85c707460e7c56788e28023234c0b1814f0022031c1408259078e05d442688f30376035c593417595b22132008c2590e6e0f1c008887d11e6083c1d74011850a21f4426826f04ce228c2fd801082db09d454f416b814a2f8a0b1c79b029e05a443e87370fda234c1e3826f041e029c451415984de0f0a0abc337011d004600888ea82ab09f40f8414f91e220a41f188d304e209643cd8bf71171037640488b881a3000c131827f078e0ffc49185cd0b9e185454a8bcf134a141425a845f087e126c2ed401b84b2006a067c72f01a2033c06e872c8273156c2ae852b0b160792072c47b13b1035e1d784a510a5025e290883480f3082c0fd400381ca1bac00186b707a21aaa001c6510006035c2cf85c70a9a1b7420a841901ae000c2cf85c70a9a0394208809706a6166c2a883c916b62a542f784c70bee01e426d84e70001025e2cd85510006099404b86af185618ea04bc6d1012e1942098c33f011d045608b834081cb04c4001813b05320a6c06b83c907c216d430880e50aae2e1c2e786d104ca0452098c0d707c2000c1e4829b05322e1c2e783ff066e04ec2da861101ca155c09c814d011204c209cc265000504c6282849908a9043e0548b1681cb000c06b83c902760a6c14c83e10759038e27484e30039025e06b8003073a025a069c3f7017602be1a1833280e70ad415b804d01be011419a8bee80c70b1419f832c80730fcc09f833f03be0f041028351008500de0a780e5006e00e4031807280070f4c00186e2814315f42f64093867e2f72041c4090305000e001865e80d70d240ef8ad3006e277a02fc09301420062003c3db067e077c1028c2100be006402680831595000e0578003000e19441ce86d0800f001c328839f072e01ac36e83f9021e139c1a4807181aa0e1a035c6c5021e1b7a003c3c705360a6400386750d761a7409e83e304e216dc09c4007800e0f1c14d829901a604f41f185b700d616642ad80710c8e2d8c31c40d38c660e5c3364071872e1fdc358400789ce01c2001c0af01a61b741cb863b0dba0e5c1c88395026214c414a80e3128a000c156863e80070a544a28297129609cc00380030c561af433f821105f20bec1f2863112aa11e447c40e381c618ba098c09b0c8618fc097c34513bd038e12c827307c20f1c14d84150822105c14c85b70b261664304861910ba2fb4282850f042212a42f5849c81a7) (ReplayFast.packedGroup 6 0x9e017878b068608ac06983f701760cbc23a84a506ea009c226888f04620a9c0b787988463113408b8230804f08ac1ef824104de1d44153823b0f32009c45e41b382de1e4a03dc34500f5065e1cb83df07fa175c2d08197036502c63aa826f04560f7c1ba873d0eb608ec45e816f016101fe13783c707be1cfc03c820b0b36273454a807e84831dc4153874084631d4c1188744847f17643bf423d84561e5a0e9c8cd1572224204ec3f5013a0d0c1eb8519043e2b2c24f8233006a0ccc257804d03a60924260423b84ba1a62111c3cb16d1037e1fb80de843f0f5c10f417184e205c2068c3e901a1037e0a080de82030cdc1ff85cf0aa22a5408081ea83a31ebc387883106720f845bf401987ea0f5c1a1821f00320742070c3e301c20ff2083c107044508e61ef83e3103108d611588cc81cf0f840734215904a08ac405402d842a16fa003c13f07b6085c1a783f509f600b427380071765039e13980e684670d0c00c417184fe09ec43440c38c32156c2e780c307f9000e13f81710005030e0618c4a8463087430d422d84b22042115c5e9034108a62a48a8d02f508960bd885b00f220f2111c391049505564218155115908860b48010843f050c1a68216843309c412a83e301cd08065b680048007312c0018bae837f0844588414f84020ff208fc11f02bd02c63ae83950eb1020609e83fd0b9a2a442e7827f0b82152c5d78c4b06aa124c22f84d106fe053c2dc80810611024605e8748810f06fc0588091010d02f605e81de838b01ac00240e187ce173a05bc3970f2d02ce235847e809303843c64027804e1d4a00cc3d7016e02cc02481c50031085e27d83f5078107460e88332842b2a54087417382e61702109c3c70dc903161f884fb06860f5c062805500d600b415180b70092291a106c7e3073a1d32028c05107360e7c3ad420187920f143f341fd893200aa0b9c17316f907ee03a874083ef0f1c4d041f5894a0052008c0111121076e210848482032c045d680890201056e2a488b082af0e443a540e18a921de2037c06f06720382077c1570de903a61cb83910f2d01ae5df8031009f0cfc03580e8804f0e5c1ca808f0f29004642a8027097e0042013c027002209bc027802f01760fdc1a183330f8e1d0c3e084a5078e0b2a027c26f07e600bc05d834303be0ccc3e387430f7e12941e3839f0b81009e008802701760fdc1a18333094a013c153877711421504452404f87ee02ec1a1832f066611d412b814103a6013a013c3f304ae0044065815b028202ec1a1832f03be0ccc1648031094a2efc01381db013a014c20e831b06f2086407741db906e20ec3b183e1014505be1a2808e81e30f5c0ed407f878e0e441ca874b00ee1d22027c3f70176032c0ad83430666129401380d710a1009e1e4826f041606dc03c84030b32166c2bd80f10aa22c24432807f004e07d40fb816f009d03c609d80f10b1907e654a8076811b0f24139808c83e70f2414941e980ee1e4a0f3c3df04da070612c83c70381008e1f0826d04b20f1c5c98c1504061f9421f85990926185423684b509ae008a0aec39f0815004644483fb02ba148c45588550e421dd400881bb041e066c10d897c82bb13ec008c26d04b20f1c0a083fb10aa1c843ba820f0516166c2cf85510b8e070c008819b177e20e444f8b77073a1f141d180390672226209cc13d023204e40ae81e903ce1622053c3cf014d07c610e825b0b3607c42c1822883e316642cd858d152a14020e9c519033e00720e8c3d708aa2c1418c4059815a0162066c59709da2fba056c0ad019a0792056c2e305de0bc44db4059936a26e2027c04f00b202b20a4c26d04aa0a242cd813b0291014e05d83f706860ccc029832e829303fc10e8148838b0adc18c4173815208fa0a4c5830aa20524113822b03a207140e940af87ea02f425880ae82e305c40b9858c80530fcc01441eb84ca17d20f2ca8515120bac4dd404b84ce012a0ebc52116e1071e0e38b5a839f0f1c2f641cd842221ea0e5c3c7038506ee1cb83e104f213640dd83a50a9506ee2a4811d037507262d08188838f03fc3b441c387be226a0b6c183174904d608e816c820703ec0858109026a045c01e402180421f0408187e2837b06f41488c15042221020cbc197115d07061cb80e6837b0954129883a837713641c0405980b2150a0dac27f023506ce434881f036309ec08d41af84e22fda0a5c25707920f8c13880e704ae052c5cb41ad904e20342198812835701a440541a991821eea0d3c39f10e103e61fd89ff073e03e20d2c7a3073a23ba0c9c20d10a1052e1e4814a8307060c0c94191841e06420c1c0cb0305014e2128052834704fc25d4073828201ca0d0c3910c0d067e27e82cc833b0e4c150419b800200120ccc26506dd057e138815e832f09bc13982711005065613782730e3503d613680f4824f0f1c093416784a6039a087c6190ab610ac5d784a5021d00a6014816682ef0f1c0bb419390ce0646106884483071c4c108883282ff0cac00a852280a71074029412784b2039a092c4ff1559033e1df80ce81f30e7446f40e380520e32067c3bd043e093a066c2f505d226ca051c485158e2f3204ac349070e019c58e407d841e182a03ac3c9019d01c627c84e901c501b62eb85a10fed0196032873480a320841ce8758800300041a4837500da)) (q (ReplayFast.packedGroup 6 0x2561e3827b000e022c0d88001012a1f1c3f7806901121fa204ac3c7000204fc0158499012e028404a806b11a9025e00088aa812b0f1c00080690142233a045c0010f45008601088a3079209740b180e0811301ac0a1824d04660152042c25302e901fe04d812e80db04ec13e83df041e2fb41f281f30b36134426a8377054e2e1c2538a950aa2099458085ef175a0d54036407387c6030a036c08b087e03da030c0630f1d00d600083c9078a1fa2003c001000e00d403087af0ebe202c158819b10521fec02781d110450186000883110020f8409f806b0ebe20a41cb8241103900d6003882503561d7a009c25300f9001e0038013006a1a2c030819b10fa20cc03680d10672013c437406d80261dbc42a806910ed01862ec885e80af21543b6806910c100d600a8013878e001c31b85610c3a00d421584a501562d7426786e500260cdc02b8061000a0fbc0358b17012a05140644061872e053202bc013066e1b9431b85610c3a2a442e6827b07c603e402b8061090a00944754061804a1e6a02bc1a1016d00d60038637152217342ad8579000222ac01a83c9078a1fd447787a302ba23a40b5809317c621440c984990112096c0ea403580021b94009833911d200d402788f3072e1e8a01ac0010349006602787e0800f1c64390800700321cdc37d80690e6601ac58a8731073e254200cc007078e06d40a640158002220a003c73b0003000405780148003001c00080150eea0064621880a80330f1c138811b0401005600080111016000400383e30eea052c12c81af03dd001e4488001802a02bc00a84bf0032000400383c9078609bc0a588008033001c00082b1002a006406288d28033074c000c035002a02bc00080070032015c00a8061018a1fb202bc3df03fe0e5c12087a4806b12fc00ac007000200d402b8285164617cc08b806d07920ac407f88c1078606140e380050336154c11b839d002a09a404285850756091406784c307ae0daa036c00100ae17cc14283f900da00140cd84e7002a09a4042832b019e0e1a036c00700ae0a1400083f909f60dd403083d703b1018603487e680af00d400380610792052c15881850336015c3874061800e01b401a800100c20802036c035000e01b41e4814b056206140cd870680db001c01a800100c2066c0b6821b145e00d4003800112820184002825300d604443d789eb025a0782030c1ff0f5d00d6003803500320ac410040358002001c27d8019056203fc002819b02da086c4a0888113d5001e01a8169000d00d600384bf0f16000401a86fb031e21ec030819b036d018655c83c907be157c1ff8793066e023c3cb403580021d4200dc26d0475006600087d6800f001c00c80010ea22ae43cb80c50f35006600380af0f16000411580b1003201b415581b30f2d00661a180af04a600043a58741013a01fa003c0010f1613ec1fa8019000a066c5b682170436250457680070e7a2ae43ad40198f1600043af83df04a6047c3a280750de1001e37d801b03f5000600084bf0002026c00c8007006a01840ff8214800f000425f800101360064003806180020f6c04d8035027e02bc1fa802b012e126420f81cf00c2184c27385a10449001e000809b003208ac01a80730eb50006298800107f200d409f84fb016604540348007014a0392003c3c7048a0a442cf85c702ba070c002800711bd045600083f9027e13ec08a80e5022a00042988035042e02cc129815f18861dba0afc3df078e2fb4137822d0b36275c1ca8a95066e07a208ac035078e1e5c262820301d902ce00083f9027e13ec37d80690e6602cc072caed000902ce01a853100021bec052c3c70386175c2d08291188605b204fc3c707be094c1cb81c3083e029409385cf0bae03ec11b8583152a16841138505052205f424c820903b9015e10887fa800300d429883c70002015c387813f09f62efc00287fb0ebe084443d81c280af0f1c01a8253027e13ec1f1827100ae085c0fb8261051e12642cf8bbf0126171c00286f50abe1e4a02bc25303fe057c08a80048003015c0008035000e2db40b6821b013e0144517409f81f207da039c1ff0f2d015e00283df006a094c1158825023e22da01ac057006901be09f84fb15d901861ed809b027e00ac04b8b750cc22c143f94035806a12fc01a809b003200d41fd8789078e08e41fe85cf152a0f6c04d813f0056025c24c82510cc100d601a805789f6068c022c249119900d611a83d9000a0394394878b078e097c0e18c4300e600742e785d102da2a542a385050932024c18f88c7011201ba00ec07318860fe409f819f043e0f6414280a5013e0c7c0308057008a128424f801d00ce00d402680b281cb04fc27d824701ca0fc457640e58472001410985ab099e1e2c072881c84271e2c394881d10ce0e5c109424980d21e2a123c235000e2db4000816d04361e0c5174235846a0012122c7330422212210bc6fb04221daa04bcb75012e085a121c76517021d1a0fcc1fd0141039607280ec8373228c3e283c9036105361e387750df6097c3ba875f0456004c31b8797066e0ce42ad812583f21e4a038cb7717b6212a023c551029900260a083d7024a00241a48071008e0daa0dbc7510ed61dbc3bf825d02762e0c0db81b88033027400c424184de049a118c4bf0462004415887f513a207ba118c775097e) (ReplayFast.packedGroup 6 0x20e410888ab10161fe4029839d113d00ee02a803a80a70f1c00a813f00a5015e005809680ab0f1c0058015000204fc391870b00a706d40e240458016224201dc015001614c4385871f0e220f141ce82188043000401d400b800e002c01080318136021c27280b501b50086005813f00d60082011c0bf1881008600a8021000a0f7c1cb8023005b09cc0934023802a0e5c1ef802100021cec04f88bd039a2142005c02104a6001c018802d07c21f9425280eb0062001c01182810172059430780f3001604a2011c015005a0f8401081890b3e171c2428023104900ee03488268063008c0108253002a0f6c09f8007005a0f840c487e50b3e12942e38485007620941f9844d018e018c1998b7900620c8201dc015005a0f84010827303820012012cc15004900b600a80690139009600081bd0e4d008e010801504a60f8c0d780ec804304fc022802100d6234a010c02d002a274445840158116001c0f1878b0efe1934011401382d2001a008c4c306d5001e0038013028200541f08021004a014c035887d000e0084012801300760042029c013000e004402985cf0aa206a2029c013090a21da01dc2b10f7500960008021002a001c008814107f600bc012803b00d600144e883970a46014c0c1821b14f9014e003802f028201ac00280130022027c42b403b804a001c0008021005e00541fd803b000a066c0c1821b00a600e4291897c80a70f840098053090a057443540538026001c00885d70b420624433403b800e008400a83e1002600441cb83c700ae09cc0b34025800e0004010802f002a0f84009801102821c540ca81890b3e171c242871700d6070439b402180261dba00ac0150027001c01080cb0026014c008814100aa00940358005072e0f8401d88bc80bb173c2eb85510b4223040c480690fa50096009802101960154029827d07c2001c008803b090a053c1cb80f9000a066c19f80250322086c30c861f127e16840c481548077173c2eb85510b42230401d4055800e017400980550042032c0a0806b0396001202ec00100260084065800700ba0e5c00280f9067e00e461081df040a0b1427f84b308e60304071405d80a60f8445e8055800e008402980110b9a175c30a85a103120154065814100d6056c002405580a6001c00880130bae16840c4806911990086009805304fa0f840038011028200841e482b111820f0c2a885cf090a234c03588cc80430084003805304fa004438180d3094a1a4c30f85a1007706243eb40218026014c13e83e1000e00440a0802f004200140358733078a02143944021800e004c017805300220f1c0e185d703921ca2009c02100a609f41f0800700220fdc02a878b04a6083c00985990b36185454a850f094a0f1c0bb82610b7e0cdc24c833300ba01dc6178455006200ec06f405d841e05dc19c80cb0e960184036800480ab0084029827d000e00440a0800100aa009c06984a50d26186454a85bf00ba0a9c3a8405d8f0e01ac3c24055800e00440298021078e09f41f081410dda1bcc55c823b09c21bdc1ff806b01dd008602a80cb00a609f41f08007002205041e3825f00ba0014035878b00fa083c01085990ffa0cdc19c8615098a00943c7405d80aa014c1e380070022097c1f0805d0f1601f4010859b066e0ce4092405d800e004411580530f0a08a43bd4055800e00bc37d40538116001c008806900a6027400080cb028201ac00283df072e090446d405380ba001c008808b00aa001c008808b078e01a403f8001000e00441fb80bb01a6014c1a18089065e024c23a888f02ca09ac05087ef07862352050c231000d01fe00088cf02b21fa202ec001000e00bc39d4055878e000438281590e5500b600088da805700043fa402184de0172003c021100200844058021000e00ac03f805501121ebc158882880570084405800700fe0154016827d04be00ac0508499072e0b7203fc055005a0f84010800700fe029440380a30f4d0296034882480ff01fc4038805073a09640fe82dc80ff0f1c13e806903f2205a02ac0210ebd00b60108007000220343b083c700d2209c0448197105500860038021005a1dbc1e3827f10aa0d0c03f8055011202a203fc343078e09fc3b7811b10aa01a412f8873021e154454a8b5b0a0a07f43da4055811209fc42a811b0f6e026c4318be304a621b41cf80e6805b008442a80010ee20f1c12f806910f200b43de80ff01c204c40d3402d8002008442a80070ee201a443c83e302e221a4093839f00fe21c2010c00700aa00b4052814704f60d0c0108089037202a61e381b504ca0f8c46080ff0aae137c070861302320e7c03b88b280430d0c1f180a3078e06d40a38021021e15445ad889e814b0294044823f0f3502963ba809595721e5a016c055000e00b405287c5078e06d404a8259112102961e381b504f6029405080890fd9028612f83c7027e026c015806b17c6126416e80a1073e230a052c06904be0f1c0da80950fcd01ce044874c805b1dd401680730ea204fc035879a80e7097c1e380730ea22a545b0802a805b0d0c12f823d012a1d2c016874c812b0d0c1e3802b0932141454a81ed021e234a02ac007012a0f1c04581b104f6000405288ab068609941e383e30002230407f854f0aae03845488613073e058403b80a90062015447240a587c6028c04ec00111dd))) (q (q (ReplayFast.packedGroup 6 0xc00a80010032009413680350082029c01380350032067400e8004802b000c0128019006a00ac105804f0016005414283f904da01e42cc857b0b0e006c0208135099e2fbc2528016803716642bd8003004a006401a802b0416013c0058015050a0fe413681f5002f2f7c58440158006009400c80350416013c005800d801e27440008040800f009c01280990a36099c0a880490009000600a8007002e03540008007002e139c0418123024200341f983870762017c0a940158002001c00b84fb00710036003800d050a005a006c00707e60034019803f002a0b14089851f00261234291804d0199005600a802f005a006c01d847700890056006803f006600c400a802900b500c60188007002605fc5a64031800e004c1f9851f01ba005a014c3f3064a2a62006c02f001a00a2017c00107e6042c084804307b200dc2b1400180320504000806b0009000655c803108660002003c007005e01540018019006a18140134055800e03d4001405180aa166c003805109021c0a028c00700a20f543874055800e014438783ed00aa1cec2908285040e147202ac72904b21722028c6fb0032014439b81ff0e51014639480510e49014e09c804e80a3006408c821d04be001c4048c150e7616640eb822f0e31013e08c8aa6809303ec1114047873204da000c0010f99011600088dc80830004478403b8002231201ac0010f3d00c6000874e805b00043c8402b8002213a013c0010fe1009600088ba80430004473401b8002225a00cc00107a6229a00bc00101b1005602c80ad002a07941738a86802b0bcc43a4013800204ca008c25f05161c241d381f0801f000447a400b800220b2004c00110fd001e0008738800b0004476400391ae0006004800507c2099400a81db000e000400180d3094a035c4458089111a06ec44240078006202c00a800507c200241e48001000606d405188a30112227a000c3c7001e0d4c001800700020f8400482650022004c41c819b004e0ff416e85cf152a17bc21f808102d2202a000c00b0002000c00387230f8e224c03a81691019004e04688908023000c377871d02960884385400f801200141f08003113e028c3ba40098006002c3e24005812e000e00480050006003c1cb839f002205bc04488e28023002400788c10aa2173c00183c9000a001c008801307c20ffc19b80bd021e10b40284013800e000405e818080230e5c55c88ea801f00240028003001e05bc0448793072a1e6a007c0950013000c0028009073e0e741cb800b001e01ec04487dc801f002c00380110025002600180050016002403d8749072a01ca004c00b000e1d2c0078012800b000c00c801b004a008400283c907c2002c00b83d7026206642e783ff066e0ce4004810f1045005e55c83c907c2001c3cb88c10aa2173c1ff8337021e03e4622801680430e541cb83e1004203a2013c395072e0f8405b80218f260f5c1e48020804b006c001801915720f84012819b000a2ae41e486fb118215442ab85cf0c260ffc5d6833709320ed40358732804b0f241ba83970dea1bdc04783d7055a040200dc003004a00140058035073a006c027839f0fbd009600583970ea1006600180191572000404e81310f460e7c4744019801600044178753072e0e7c00c800480430ab4080808e8037002c3f34013841a0e5c0ab4011817a1f6a007c39b0121000e0078003002600441f083c907fa173c2a88bdb11822a54000801b004e14a43c280f10f0d00461e3800f0026000c01083e104f200940168007050206ec01580b9186a002c12f83fd0b9e017454a83d706920044281402d8016049c3d5402b8016049c3ea40258016049c3a3402187c2002c01687c88027000c0078007000200ac1e48013118215442e783fd07ba0a7c46480890041004e0078003000e00043b08027085a1e72001c00f004a0f1c06580030062002c4e981b500261f2a018c0cb00060f8c00583c707fa097c0c6874680070f8c09e800703c60f2412e80e107fa041407e85cd0b9e000c0234025801600941e4825d01c203fc045402580021d4c36687d080370fac3ab40039522000a009c27f02e5003e00d800f07c20f241fe85cf0aa223042eb85a10b9a18540058001006214a412180490335003e00d83e1001e002c1e3825f07fa173c54a85030986004c002834907ae2a5c4ee803f021a050c035401380360f1c1f083fd0b9a185400585490e8a06d400987a88037003c12f80410792006c0cd800500760d241eb81eb0b36009200dc0010562245c3c0801b0f190106005825f00021d4c3e887d9078e079c0cd8044806b002c3a8402b801600aa018c6f302f61bc2007c3c700620f841fe85cd0b9e18542a88035001e23045ed85490ef500d600580310a5e1f9a018c00b000e0004032805300620014007803507c615442ab85cf0c260e8c02a8339035a311402040558002061a029c00b00021fa40348752801f066c00583c907fa173c2a888c10df22f6c0078b810ecd0116005800702d2000438287b3037e1ec2018c001056200c201dc00b00021f6439588471702001c0008169031500d60cd800b006a000446080710df900c608387988017002c01d8031000d002e01d800b002a001c0228397073a0e7c44e80bd11290116005853102560f1c02280e700ad00ee009800b002a000402285310076) (ReplayFast.packedGroup 3 0x640018253004a09b401a88af0b32161c000800b101205e4608800e800300d401280190006000401582110292009c009826d115e16742968523002210cc1fc84c3000a01bc020811d001a0dc40238020801b004c29183f9006a009400c8003000200ac1088149004e001c0048433000a01bc020802304da22bc2ce852d0206042c084801f073200f45f980670042124415683048003001c0048281000600d400c802504da000402089d1001e0fe43028433004e012c00240078032000c0128035002a002c003800c802b0064129802504da00d410e8052800f00540018017041e0144012826d006a00643028006802f)) (q (ReplayFast.packedGroup 1 0x27442168040800b001c004800100a21b54001c00b000a00640018253006a0094404800e800b001c00480190006094c01a8b6d0da60102000c0070012) (ReplayFast.packedGroup 0 0x1e98019006a00940038009000201440018005001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16868 : (runProg 6 (evenMask 217) (s16868,get4 s16868 0) p16868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h16 h56 h62 h64 h80 h84 h92 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s16868 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5231 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1193,(R (R Z7294 u16 16) u80 80),Z1193,Z1193⟩,(R (R Z2460 u16 16) u64 64),Z3855⟩,⟨⟨(R u1 Z207 1),Z5580,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1593 93),(R Z7687 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z4350⟩,⟨⟨Z472,Z5996,Z472,Z472⟩,Z1857,(R (R u62 (R Z3180 u61 61) 62) u64 64),Z4761⟩,⟨⟨(R Z907 u20 20),(R Z6544 u108 108),(R Z907 u20 20),(R Z907 u20 20)⟩,Z2212,Z3547,(R (R Z5001 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5270,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1316,(R (R (R Z7416 u16 16) u80 80) u108 108),Z1316,Z1316⟩,(R u113 Z2509 113),(R Z3974 u76 76)⟩,⟨⟨(R u102 Z291 102),(R Z5637 u90 90),(R u102 Z291 102),(R u102 Z291 102)⟩,(R u113 (R u65 Z1705 65) 113),(R u102 Z2779 102),(R Z4475 u91 91)⟩,⟨⟨Z551,(R (R Z6110 u16 16) u80 80),Z551,Z551⟩,(R u103 Z2008 103),(R u124 Z3296 124),(R (R (R Z4834 u56 56) u90 90) u120 120)⟩,⟨⟨(R u84 Z1025 84),(R (R Z6733 u16 16) u80 80),(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R Z2266 u60 60),Z3619,(R Z5050 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5453 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1486 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2529 49),(R Z4094 u76 76)⟩,⟨⟨(R u103 Z341 103),(R Z5710 u96 96),(R u103 Z341 103),(R u103 Z341 103)⟩,(R Z1788 u39 39),Z2942,(R (R Z4575 u56 56) u120 120)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6302 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u103 (R u102 Z2058 102) 103),Z3375,(R Z4907 u76 76)⟩,⟨⟨Z1091,(R (R Z6932 u16 16) u80 80),Z1091,Z1091⟩,(R u109 (R Z2328 u101 101) 109),Z3729,(R Z5121 u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5535 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1508 29),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2587 49),(R (R Z4176 u56 56) u120 120)⟩,⟨⟨(R Z379 u16 16),Z5773,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1828,(R u124 Z3026 124),(R (R Z4694 u56 56) u120 120)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z6345 u16 16) u64 64) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2170,Z3465,(R Z4936 u76 76)⟩,⟨⟨Z1147,(R (R Z7080 u16 16) u80 80),Z1147,Z1147⟩,(R u45 Z2385 45),Z3793,Z5156⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5242 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1201,(R (R Z7301 u16 16) u80 80),Z1201,Z1201⟩,(R (R Z2486 u80 80) u108 108),Z3873⟩,⟨⟨Z247,(R (R (R (R Z5594 u56 56) u90 90) u91 91) u120 120),Z247,Z247⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z7797 u108 108),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),Z4402⟩,⟨⟨Z492,Z6024,Z492,Z492⟩,(R (R Z1894 u38 38) u39 39),Z3211,Z4770⟩,⟨⟨(R Z960 u20 20),Z6572,(R Z960 u20 20),(R Z960 u20 20)⟩,(R Z2237 u108 108),Z3574,(R (R Z5007 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5299 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1329 u28 28),(R (R Z7424 u16 16) u80 80),(R Z1329 u28 28),(R Z1329 u28 28)⟩,(R u113 Z2514 113),(R Z4002 u91 91)⟩,⟨⟨Z300,(R Z5646 u90 90),Z300,Z300⟩,Z1736,(R (R Z2810 u39 39) u56 56),(R (R (R Z4498 u56 56) u91 91) u120 120)⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z6136,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,(R u103 Z2020 103),Z3320,(R (R (R Z4855 u56 56) u96 96) u120 120)⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),(R (R Z6784 u16 16) u80 80),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,(R u45 Z2302 45),Z3639,(R Z5061 u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5490 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1494 93),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2551 113),(R Z4102 u76 76)⟩,⟨⟨Z347,(R Z5732 u96 96),Z347,Z347⟩,(R u103 Z1808 103),(R u124 Z2975 124),Z4654⟩,⟨⟨(R Z692 u16 16),(R (R Z6312 u16 16) u80 80),(R Z692 u16 16),(R Z692 u16 16)⟩,(R u109 Z2110 109),Z3433,(R Z4911 u76 76)⟩,⟨⟨Z1107,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1107,Z1107⟩,(R u45 Z2333 45),Z3741,(R (R Z5127 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5541 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R Z7481 u16 16) u80 80),(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,(R u49 Z2591 49),(R Z4211 u96 96)⟩,⟨⟨Z389,(R (R Z5785 u56 56) u120 120),Z389,Z389⟩,Z1832,(R u124 Z3033 124),(R (R Z4718 u56 56) u120 120)⟩,⟨⟨(R Z774 u80 80),Z6368,(R Z774 u80 80),(R Z774 u80 80)⟩,Z2182,Z3491,(R Z4961 u76 76)⟩,⟨⟨Z1154,(R (R Z7189 u16 16) u80 80),Z1154,Z1154⟩,(R u45 Z2398 45),Z3800,Z5177⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5254 u56 56) u91 91) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1215,(R (R Z7402 u16 16) u80 80),Z1215,Z1215⟩,(R u49 Z2493 49),Z3878⟩,⟨⟨(R u102 Z277 102),(R (R (R (R Z5604 u56 56) u90 90) u96 96) u120 120),(R u102 Z277 102),(R u102 Z277 102)⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u124 (R u84 Z2674 84) 124),(R Z4431 u90 90)⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z6064,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,(R u102 Z1965 102),Z3244,(R Z4800 u90 90)⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R Z6604 u108 108),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,Z2243,Z3593,(R Z5016 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5309 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1382 u28 28),(R (R Z7428 u16 16) u80 80),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u113 Z2518 113),(R Z4050 u76 76)⟩,⟨⟨Z329,(R (R (R (R Z5659 u56 56) u91 91) u96 96) u120 120),Z329,Z329⟩,(R u102 Z1751 102),(R u103 Z2833 103),(R Z4531 u96 96)⟩,⟨⟨Z580,(R (R Z6174 u16 16) u80 80),Z580,Z580⟩,(R u103 (R Z2026 u101 101) 103),Z3337,(R (R Z4864 u56 56) u120 120)⟩,⟨⟨(R u84 Z1034 84),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R u109 Z2314 109),Z3649,Z5072⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5505 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1500,(R (R Z7459 u16 16) u80 80),Z1500,Z1500⟩,(R u113 Z2557 113),(R (R (R Z4107 u56 56) u76 76) u120 120)⟩,⟨⟨Z357,(R Z5738 u96 96),Z357,Z357⟩,Z1820,Z3011,(R (R Z4659 u56 56) u120 120)⟩,⟨⟨(R Z718 u80 80),(R (R (R Z6322 u16 16) u80 80) u108 108),(R Z718 u80 80),(R Z718 u80 80)⟩,(R u109 Z2122 109),Z3452,(R (R (R Z4917 u56 56) u76 76) u120 120)⟩,⟨⟨Z1114,(R (R Z7069 u16 16) u80 80),Z1114,Z1114⟩,(R u109 Z2356 109),Z3761,(R Z5137 u91 91)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5550,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u29 Z1556 29),(R (R Z7486 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2605 113),(R (R Z4238 u56 56) u120 120)⟩,⟨⟨(R u1 Z414 1),(R (R Z5853 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1836,(R u124 (R u92 Z3087 92) 124),(R (R Z4739 u76 76) u91 91)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6392,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z2186 u108 108),Z3500,(R Z4978 u76 76)⟩,⟨⟨Z1161,(R (R (R Z7195 u16 16) u80 80) u108 108),Z1161,Z1161⟩,(R u109 Z2420 109),Z3821,(R (R Z5183 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5262 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1239 84),(R (R Z7411 u16 16) u80 80),(R u84 Z1239 84),(R u84 Z1239 84)⟩,(R u49 Z2502 49),Z3882⟩,⟨⟨Z287,(R (R (R Z5613 u56 56) u90 90) u120 120),Z287,Z287⟩,(R u49 (R u1 Z1678 1) 49),Z2734,(R Z4452 u90 90)⟩,⟨⟨Z518,Z6084,Z518,Z518⟩,(R u102 (R Z1972 u101 101) 102),Z3258,(R (R Z4822 u56 56) u120 120)⟩,⟨⟨(R u84 Z1021 84),(R Z6640 u108 108),(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z2251,Z3614,(R Z5041 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5439 u56 56) u90 90) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1475 29),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2524 49),(R (R Z4075 u76 76) u91 91)⟩,⟨⟨Z334,(R (R (R Z5694 u56 56) u91 91) u120 120),Z334,Z334⟩,(R u102 Z1757 102),(R u113 Z2927 113),(R Z4550 u96 96)⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z6280,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,Z2048,Z3353,(R (R Z4894 u56 56) u120 120)⟩,⟨⟨(R u29 Z1057 29),(R Z6856 u108 108),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u109 Z2320 109),Z3689,Z5110⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5522 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u49 Z2577 49),(R Z4146 u96 96)⟩,⟨⟨Z365,(R Z5746 u96 96),Z365,Z365⟩,Z1824,Z3018,Z4675⟩,⟨⟨Z722,(R (R Z6336 u16 16) u80 80),Z722,Z722⟩,Z2152,Z3460,(R Z4927 u76 76)⟩,⟨⟨Z1142,(R (R Z7074 u16 16) u80 80),Z1142,Z1142⟩,(R u109 Z2362 109),Z3765,(R Z5147 u96 96)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z5571,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u29 Z1566 29),(R Z7651 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2615 113),(R Z4318 u90 90)⟩,⟨⟨(R u65 Z447 65),(R (R Z5969 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1847,(R u124 (R Z3099 u108 108) 124),(R Z4745 u76 76)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6444,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2197,Z3528,(R (R (R Z4991 u76 76) u91 91) u96 96)⟩,⟨⟨Z1180,(R (R Z7200 u16 16) u80 80),Z1180,Z1180⟩,(R u109 Z2424 109),Z3847,(R Z5211 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5234,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1195,(R (R Z7295 u16 16) u80 80),Z1195,Z1195⟩,(R (R Z2461 u16 16) u64 64),Z3861⟩,⟨⟨(R u65 Z221 65),(R (R Z5583 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1594 93),(R Z7741 u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R (R Z2651 u20 20) u56 56),(R (R Z4354 u56 56) u120 120)⟩,⟨⟨Z475,(R Z6004 u108 108),Z475,Z475⟩,(R Z1865 u108 108),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z4764 u56 56) u120 120)⟩,⟨⟨(R Z934 u90 90),Z6548,(R Z934 u90 90),(R Z934 u90 90)⟩,Z2230,Z3564,(R (R Z5002 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5273 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1325,(R (R Z7419 u16 16) u80 80),Z1325,Z1325⟩,(R u113 Z2510 113),Z3978⟩,⟨⟨(R u102 Z292 102),(R (R (R Z5639 u56 56) u90 90) u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,Z1712,(R (R Z2782 u120 120) u126 126),(R Z4486 u91 91)⟩,⟨⟨Z556,(R (R Z6112 u16 16) u80 80),Z556,Z556⟩,(R u103 Z2009 103),(R (R (R Z3314 u96 96) u120 120) u126 126),(R Z4837 u90 90)⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),(R (R Z6749 u16 16) u80 80),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,(R u45 Z2297 45),Z3620,(R (R (R Z5053 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z88,(R Z5457 u96 96),Z88,Z88⟩,⟨(R u93 Z1488 93),(R (R Z7451 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2531 49),(R Z4095 u76 76)⟩,⟨⟨Z343,(R Z5711 u96 96),Z343,Z343⟩,Z1789,Z2946,(R (R Z4576 u56 56) u120 120)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6304 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u103 (R u102 Z2060 102) 103),Z3384,(R (R Z4908 u76 76) u90 90)⟩,⟨⟨Z1095,(R (R Z6934 u16 16) u80 80),Z1095,Z1095⟩,Z2329,Z3733,(R Z5122 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5536 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2588 49),(R Z4203 u90 90)⟩,⟨⟨Z380,(R (R Z5775 u56 56) u120 120),Z380,Z380⟩,Z1829,(R u124 Z3028 124),(R (R Z4695 u56 56) u120 120)⟩,⟨⟨Z768,(R (R (R Z6346 u16 16) u64 64) u80 80),Z768,Z768⟩,Z2171,Z3467,(R (R Z4953 u76 76) u90 90)⟩,⟨⟨Z1148,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1148,Z1148⟩,(R u45 Z2386 45),Z3794,Z5172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5243 u56 56) u90 90) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1203,(R (R Z7303 u16 16) u80 80),Z1203,Z1203⟩,(R (R Z2487 u80 80) u108 108),Z3874⟩,⟨⟨Z249,(R (R Z5601 u90 90) u96 96),Z249,Z249⟩,(R (R Z1628 u28 28) u64 64),(R u124 Z2662 124),(R (R Z4405 u56 56) u120 120)⟩,⟨⟨Z503,(R (R Z6044 u16 16) u80 80),Z503,Z503⟩,(R u102 Z1961 102),(R (R Z3233 u61 61) u64 64),(R Z4771 u90 90)⟩,⟨⟨(R u84 Z968 84),(R Z6576 u108 108),(R u84 Z968 84),(R u84 Z968 84)⟩,(R Z2238 u108 108),Z3575,(R (R (R (R Z5008 u56 56) u76 76) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5302,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1330 u28 28),(R (R Z7425 u16 16) u80 80),(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u113 Z2515 113),Z4023⟩,⟨⟨Z308,(R (R (R Z5649 u56 56) u90 90) u120 120),Z308,Z308⟩,(R Z1737 u38 38),(R Z2813 u39 39),(R (R (R Z4499 u56 56) u91 91) u120 120)⟩,⟨⟨(R (R Z563 u76 76) u91 91),(R Z6144 u108 108),(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,(R u103 Z2022 103),Z3321,(R Z4858 u96 96)⟩,⟨⟨(R u84 Z1031 84),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u45 Z2305 45),Z3642,(R Z5062 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5493,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1497 93),(R (R Z7455 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2554 113),(R Z4103 u76 76)⟩,⟨⟨Z353,(R Z5733 u96 96),Z353,Z353⟩,(R u103 Z1809 103),(R u124 Z2986 124),Z4655⟩,⟨⟨(R Z694 u16 16),(R (R Z6313 u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u109 Z2115 109),Z3434,(R Z4914 u76 76)⟩,⟨⟨Z1108,(R (R Z7038 u16 16) u80 80),Z1108,Z1108⟩,(R u62 (R u45 Z2335 45) 62),Z3756,(R Z5132 u91 91)⟩⟩,⟨⟨⟨Z141,Z5544,Z141,Z141⟩,⟨Z1553,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1553,Z1553⟩,(R u113 Z2602 113),Z4215⟩,⟨⟨Z392,(R (R Z5839 u56 56) u120 120),Z392,Z392⟩,Z1833,(R u124 (R u92 Z3082 92) 124),(R (R Z4719 u56 56) u120 120)⟩,⟨⟨Z776,(R Z6376 u108 108),Z776,Z776⟩,(R Z2183 u108 108),Z3493,(R (R (R Z4962 u56 56) u76 76) u120 120)⟩,⟨⟨Z1155,(R (R Z7190 u16 16) u80 80),Z1155,Z1155⟩,(R u109 (R u103 Z2410 103) 109),Z3810,Z5178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5257 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z7406 u16 16) u80 80),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,(R u49 Z2496 49),Z3879⟩,⟨⟨(R u102 Z282 102),(R (R Z5607 u90 90) u96 96),(R u102 Z282 102),(R u102 Z282 102)⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u49 Z2682 49),(R Z4442 u90 90)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z6068,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,(R u102 Z1966 102),Z3246,(R (R Z4809 u56 56) u120 120)⟩,⟨⟨(R u84 Z1018 84),Z6616,(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z2246,Z3594,(R (R (R Z5017 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5427 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1383 u28 28),(R (R Z7429 u16 16) u80 80),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2519 113),(R Z4055 u76 76)⟩,⟨⟨(R u103 Z330 103),(R Z5666 u91 91),(R u103 Z330 103),(R u103 Z330 103)⟩,Z1754,(R Z2835 u120 120),(R Z4534 u96 96)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z6200,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u103 (R Z2027 u101 101) 103),Z3339,(R (R Z4885 u56 56) u120 120)⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),Z6840,(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,(R u109 Z2316 109),Z3651,Z5101⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5516 u90 90),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1501 29),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2558 113),Z4130⟩,⟨⟨Z359,(R (R (R Z5739 u56 56) u96 96) u120 120),Z359,Z359⟩,Z1821,Z3012,(R (R Z4660 u56 56) u120 120)⟩,⟨⟨(R Z719 u80 80),(R (R (R Z6324 u16 16) u80 80) u108 108),(R Z719 u80 80),(R Z719 u80 80)⟩,Z2136,Z3454,(R Z4920 u76 76)⟩,⟨⟨Z1117,(R (R Z7070 u16 16) u80 80),Z1117,Z1117⟩,(R u109 (R u102 Z2357 102) 109),Z3762,(R Z5141 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5566,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u29 Z1557 29),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2612 113),(R (R Z4239 u56 56) u120 120)⟩,⟨⟨(R u65 Z434 65),(R (R Z5859 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1837,(R u124 (R u92 Z3091 92) 124),(R (R Z4740 u76 76) u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6396,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z2188 u108 108),Z3501,(R (R Z4981 u76 76) u90 90)⟩,⟨⟨Z1167,(R (R Z7196 u16 16) u80 80),Z1167,Z1167⟩,(R u109 Z2421 109),Z3823,Z5186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5263 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1251 u96 96) u120 120),(R (R Z7413 u16 16) u80 80),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,(R u49 Z2505 49),Z3883⟩,⟨⟨(R u102 Z288 102),(R Z5616 u90 90),(R u102 Z288 102),(R u102 Z288 102)⟩,(R u49 (R u1 Z1679 1) 49),(R u62 Z2743 62),(R (R (R Z4454 u56 56) u90 90) u120 120)⟩,⟨⟨Z519,Z6088,Z519,Z519⟩,(R u102 (R Z1973 u101 101) 102),Z3260,Z4825⟩,⟨⟨(R u84 Z1022 84),Z6676,(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z2253,Z3615,(R (R (R Z5043 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5442 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1477 29),(R (R Z7444 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2525 49),(R (R Z4079 u76 76) u96 96)⟩,⟨⟨(R u103 Z335 103),(R (R (R Z5698 u56 56) u91 91) u120 120),(R u103 Z335 103),(R u103 Z335 103)⟩,Z1762,(R u113 Z2933 113),(R Z4551 u96 96)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6296 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R (R Z2052 u38 38) u39 39),Z3357,(R (R Z4900 u56 56) u120 120)⟩,⟨⟨(R u93 Z1070 93),Z6857,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2321 109),Z3691,(R (R Z5111 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5526 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1505 29),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2578 49),Z4162⟩,⟨⟨Z366,(R (R (R Z5749 u56 56) u96 96) u120 120),Z366,Z366⟩,Z1825,(R Z3020 u60 60),(R (R Z4678 u56 56) u120 120)⟩,⟨⟨Z724,(R (R Z6341 u16 16) u80 80),Z724,Z724⟩,Z2157,Z3462,(R Z4930 u76 76)⟩,⟨⟨Z1143,(R (R (R Z7075 u16 16) u80 80) u108 108),Z1143,Z1143⟩,(R u109 (R u102 Z2364 102) 109),Z3767,Z5150⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5572,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u29 Z1567 29),(R Z7653 u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2616 113),(R Z4322 u91 91)⟩,⟨⟨Z459,(R (R Z5972 u16 16) u80 80),Z459,Z459⟩,Z1848,(R u109 (R u93 Z3147 93) 109),(R (R (R Z4747 u56 56) u76 76) u120 120)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6468 u108 108),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2198,Z3536,(R (R Z4995 u76 76) u91 91)⟩,⟨⟨Z1181,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1181,Z1181⟩,Z2435,Z3850,(R (R Z5218 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5236 u90 90) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1196,(R (R Z7298 u16 16) u80 80),Z1196,Z1196⟩,Z2475,Z3866⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5587 u90 90) u91 91) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1595 93),Z7742,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R (R Z2652 u20 20) u60 60),(R Z4374 u91 91)⟩,⟨⟨Z476,Z6008,Z476,Z476⟩,(R Z1868 u108 108),(R (R u62 (R Z3182 u61 61) 62) u64 64),Z4767⟩,⟨⟨Z936,Z6556,Z936,Z936⟩,Z2235,Z3566,(R (R Z5005 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5294 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1327,(R (R Z7421 u16 16) u80 80),Z1327,Z1327⟩,(R u113 Z2512 113),Z3990⟩,⟨⟨(R u102 Z293 102),(R Z5642 u90 90),(R u102 Z293 102),(R u102 Z293 102)⟩,(R Z1734 u38 38),Z2787,(R Z4487 u91 91)⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z6116,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,(R u103 Z2010 103),Z3318,(R (R (R Z4845 u56 56) u91 91) u120 120)⟩,⟨⟨(R u84 Z1027 84),(R (R Z6764 u16 16) u80 80),(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R u45 Z2298 45),Z3632,Z5059⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5460 u56 56) u96 96) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1491 93),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2532 49),(R Z4098 u76 76)⟩,⟨⟨(R u103 Z344 103),(R Z5712 u96 96),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u103 Z1796 103),(R u62 Z2965 62),Z4587⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6309 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u102 Z2069 102),Z3385,(R (R Z4909 u76 76) u91 91)⟩,⟨⟨Z1101,(R (R (R Z6939 u16 16) u80 80) u108 108),Z1101,Z1101⟩,(R u45 Z2330 45),Z3735,(R (R (R Z5123 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5537 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z7477 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2589 49),(R Z4206 u91 91)⟩,⟨⟨Z382,Z5778,Z382,Z382⟩,Z1830,(R u124 Z3030 124),(R (R Z4696 u56 56) u120 120)⟩,⟨⟨(R Z771 u80 80),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,Z2179,Z3488,(R (R Z4955 u76 76) u96 96)⟩,⟨⟨Z1149,(R (R Z7173 u16 16) u80 80),Z1149,Z1149⟩,(R u45 Z2394 45),Z3797,Z5173⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5246 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1204,(R (R Z7305 u16 16) u80 80),Z1204,Z1204⟩,(R u49 Z2490 49),Z3875⟩,⟨⟨Z261,(R (R Z5602 u90 90) u96 96),Z261,Z261⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u124 Z2668 124),(R (R Z4406 u56 56) u120 120)⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z6048,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,(R u102 Z1962 102),(R (R Z3234 u61 61) u64 64),(R Z4773 u96 96)⟩,⟨⟨(R Z988 u91 91),Z6588,(R Z988 u91 91),(R Z988 u91 91)⟩,(R Z2239 u108 108),Z3589,(R (R Z5011 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5303 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1380,(R (R Z7426 u16 16) u80 80),Z1380,Z1380⟩,(R u113 Z2516 113),(R (R Z4034 u56 56) u120 120)⟩,⟨⟨(R Z322 u39 39),(R (R Z5656 u91 91) u96 96),(R Z322 u39 39),(R Z322 u39 39)⟩,(R u102 Z1749 102),(R u103 Z2827 103),(R Z4515 u96 96)⟩,⟨⟨Z569,Z6156,Z569,Z569⟩,(R u103 (R Z2024 u101 101) 103),Z3324,Z4861⟩,⟨⟨(R u92 (R u84 Z1032 84) 92),(R (R Z6787 u16 16) u80 80),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,(R (R u45 Z2312 45) u61 61),Z3644,Z5068⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5495 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1498 93),(R (R Z7456 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2555 113),(R (R (R Z4105 u56 56) u76 76) u120 120)⟩,⟨⟨Z354,(R (R (R Z5734 u56 56) u96 96) u120 120),Z354,Z354⟩,Z1815,(R (R Z2997 u90 90) u126 126),Z4656⟩,⟨⟨(R Z695 u16 16),(R (R Z6316 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u109 Z2116 109),Z3437,(R Z4915 u76 76)⟩,⟨⟨Z1111,(R (R Z7053 u16 16) u80 80),Z1111,Z1111⟩,(R u45 Z2336 45),Z3758,(R Z5133 u91 91)⟩⟩,⟨⟨⟨Z148,Z5545,Z148,Z148⟩,⟨(R u29 Z1554 29),(R (R Z7484 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2603 113),Z4231⟩,⟨⟨(R Z400 u80 80),(R (R Z5843 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1834,(R u124 Z3083 124),(R Z4733 u76 76)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6384,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z2184 u108 108),Z3495,(R (R Z4968 u76 76) u96 96)⟩,⟨⟨Z1158,(R (R Z7193 u16 16) u80 80),Z1158,Z1158⟩,(R u109 Z2412 109),Z3818,(R (R Z5179 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5258 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1228 84),(R (R Z7409 u16 16) u80 80),(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R u49 Z2497 49),Z3880⟩,⟨⟨(R u102 Z283 102),(R Z5610 u90 90),(R u102 Z283 102),(R u102 Z283 102)⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2708 113),(R Z4450 u90 90)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z6074 u108 108),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,(R u102 Z1969 102),Z3247,(R Z4815 u96 96)⟩,⟨⟨(R u84 Z1019 84),(R Z6632 u108 108),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2247,Z3595,(R Z5020 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5432 u90 90) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1468 29),(R (R Z7431 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2521 113),(R Z4062 u76 76)⟩,⟨⟨Z332,(R (R (R Z5668 u56 56) u91 91) u120 120),Z332,Z332⟩,(R u102 Z1755 102),(R u49 Z2895 49),(R (R (R Z4538 u56 56) u96 96) u120 120)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z6220,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,(R u103 (R Z2029 u101 101) 103),Z3351,Z4888⟩,⟨⟨(R u84 Z1038 84),(R Z6841 u108 108),(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R u109 Z2317 109),Z3665,Z5108⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5517 u56 56) u90 90) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1502 29),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2575,(R Z4138 u90 90)⟩,⟨⟨Z360,(R Z5742 u96 96),Z360,Z360⟩,Z1822,Z3016,Z4672⟩,⟨⟨(R Z720 u80 80),(R (R Z6325 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,Z2150,Z3456,(R Z4923 u76 76)⟩,⟨⟨Z1119,(R (R Z7072 u16 16) u80 80),Z1119,Z1119⟩,(R u109 Z2359 109),Z3763,(R Z5142 u96 96)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5567,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u29 Z1564 29),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2613 113),Z4251⟩,⟨⟨(R u65 Z440 65),(R (R Z5865 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1838,(R u124 (R u92 Z3093 92) 124),(R Z4741 u76 76)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6416,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2189,Z3505,(R (R (R (R Z4987 u56 56) u76 76) u90 90) u120 120)⟩,⟨⟨Z1170,(R (R Z7198 u16 16) u80 80),Z1170,Z1170⟩,(R u109 (R u103 Z2422 103) 109),Z3830,(R (R Z5189 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5264 u56 56) u96 96) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1255 29),(R (R Z7414 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2506 113),Z3885⟩,⟨⟨(R u102 Z289 102),(R Z5632 u90 90),(R u102 Z289 102),(R u102 Z289 102)⟩,(R u113 (R u65 Z1695 65) 113),(R (R Z2757 u38 38) u56 56),(R Z4467 u90 90)⟩,⟨⟨Z522,Z6096,Z522,Z522⟩,(R u102 (R Z1974 u101 101) 102),Z3261,(R (R Z4827 u90 90) u96 96)⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),Z6692,(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,Z2255,Z3616,(R Z5046 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5448 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z7445 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u49 Z2526 49),(R Z4082 u76 76)⟩,⟨⟨(R u103 Z336 103),(R Z5701 u91 91),(R u103 Z336 103),(R u103 Z336 103)⟩,(R Z1786 u39 39),(R u113 Z2934 113),Z4563⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z6300 u16 16) u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R (R (R Z2053 u38 38) u39 39) u56 56),Z3359,(R Z4904 u76 76)⟩,⟨⟨(R u93 Z1076 93),(R Z6863 u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2323 109),Z3710,Z5114⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5527 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1506 29),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2579 49),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨Z369,Z5769,Z369,Z369⟩,Z1826,(R Z3022 u60 60),(R (R Z4679 u56 56) u120 120)⟩,⟨⟨(R Z745 u16 16),(R (R Z6342 u16 16) u80 80),(R Z745 u16 16),(R Z745 u16 16)⟩,Z2158,Z3463,(R Z4931 u76 76)⟩,⟨⟨Z1144,(R (R Z7076 u16 16) u80 80),Z1144,Z1144⟩,Z2382,Z3769,Z5151⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5573 u56 56) u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u29 Z1568 29),(R (R Z7672 u64 64) u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2617 113),(R Z4326 u96 96)⟩,⟨⟨Z465,Z5976,Z465,Z465⟩,Z1854,(R u109 (R u93 Z3150 93) 109),(R Z4750 u76 76)⟩,⟨⟨Z883,(R Z6492 u64 64),Z883,Z883⟩,Z2199,Z3540,(R (R Z4997 u76 76) u91 91)⟩,⟨⟨Z1183,(R Z7237 u64 64),Z1183,Z1183⟩,(R (R Z2458 u16 16) u64 64),Z3853,(R Z5224 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5240 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1198,(R (R (R Z7300 u16 16) u80 80) u108 108),Z1198,Z1198⟩,(R (R Z2483 u80 80) u108 108),Z3868⟩,⟨⟨(R Z244 u101 101),(R (R Z5593 u90 90) u91 91),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z7748 u108 108),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z4378 u96 96)⟩,⟨⟨Z478,Z6012,Z478,Z478⟩,(R Z1870 u108 108),(R u62 (R Z3183 u61 61) 62),Z4769⟩,⟨⟨(R Z959 u20 20),Z6560,(R Z959 u20 20),(R Z959 u20 20)⟩,(R Z2236 u108 108),Z3572,(R (R Z5006 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5297,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1328 u28 28),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R u113 Z2513 113),(R Z3998 u90 90)⟩,⟨⟨Z294,(R (R (R Z5643 u56 56) u90 90) u120 120),Z294,Z294⟩,(R Z1735 u38 38),Z2802,(R Z4494 u91 91)⟩,⟨⟨(R (R Z561 u76 76) u91 91),Z6132,(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,(R u103 Z2013 103),Z3319,(R Z4848 u91 91)⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),(R (R Z6783 u16 16) u80 80),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,(R u45 Z2301 45),Z3633,(R Z5060 u90 90)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5463 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1492 93),(R (R Z7453 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2549 113),(R Z4099 u76 76)⟩,⟨⟨(R u103 Z346 103),(R (R (R Z5713 u56 56) u96 96) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,Z1800,(R Z2970 u60 60),Z4652⟩,⟨⟨Z671,(R (R Z6310 u16 16) u80 80),Z671,Z671⟩,(R u45 Z2084 45),Z3395,(R (R Z4910 u76 76) u96 96)⟩,⟨⟨Z1102,(R (R Z6944 u16 16) u80 80),Z1102,Z1102⟩,(R u62 (R u45 Z2332 45) 62),Z3739,(R Z5126 u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5538 u56 56) u96 96) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1534 93),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2590 49),(R Z4210 u96 96)⟩,⟨⟨Z385,(R (R Z5779 u56 56) u120 120),Z385,Z385⟩,Z1831,(R u124 Z3031 124),Z4706⟩,⟨⟨(R Z773 u80 80),Z6352,(R Z773 u80 80),(R Z773 u80 80)⟩,Z2180,Z3489,(R Z4959 u76 76)⟩,⟨⟨Z1151,(R (R Z7188 u16 16) u80 80),Z1151,Z1151⟩,(R u45 Z2395 45),Z3799,(R (R Z5174 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5253 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1209,(R (R Z7399 u16 16) u80 80),Z1209,Z1209⟩,(R u49 Z2491 49),Z3876⟩,⟨⟨(R Z270 u38 38),(R (R Z5603 u90 90) u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,(R (R Z1630 u16 16) u64 64),(R u124 (R u84 Z2669 84) 124),(R (R Z4407 u56 56) u120 120)⟩,⟨⟨(R Z507 u76 76),Z6052,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u102 Z1963 102),(R (R Z3235 u61 61) u64 64),(R (R Z4780 u56 56) u120 120)⟩,⟨⟨(R u84 Z1016 84),Z6596,(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R Z2240 u108 108),Z3591,(R Z5014 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5306,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1381 u28 28),(R (R (R Z7427 u16 16) u80 80) u108 108),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u113 Z2517 113),(R (R Z4035 u56 56) u120 120)⟩,⟨⟨(R Z323 u39 39),(R (R Z5658 u91 91) u96 96),(R Z323 u39 39),(R Z323 u39 39)⟩,(R u102 Z1750 102),(R u103 Z2830 103),(R Z4527 u96 96)⟩,⟨⟨Z574,Z6160,Z574,Z574⟩,(R u103 (R Z2025 u101 101) 103),Z3331,Z4862⟩,⟨⟨(R u92 (R u84 Z1033 84) 92),(R (R Z6791 u16 16) u80 80),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,(R u109 Z2313 109),Z3647,(R (R Z5069 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5499 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1499 93),(R (R Z7457 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2556 113),(R (R (R Z4106 u56 56) u76 76) u120 120)⟩,⟨⟨Z356,(R Z5737 u96 96),Z356,Z356⟩,Z1818,Z2999,(R (R Z4658 u56 56) u120 120)⟩,⟨⟨Z714,(R (R (R Z6321 u16 16) u80 80) u108 108),Z714,Z714⟩,(R u109 Z2121 109),Z3451,(R Z4916 u76 76)⟩,⟨⟨Z1113,(R (R Z7068 u16 16) u80 80),Z1113,Z1113⟩,(R u62 (R u45 Z2339 45) 62),Z3759,(R (R (R Z5134 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨Z159,(R (R Z5547 u56 56) u120 120),Z159,Z159⟩,⟨(R u29 Z1555 29),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2604 113),Z4234⟩,⟨⟨Z402,(R (R Z5849 u56 56) u120 120),Z402,Z402⟩,Z1835,(R u124 (R u92 Z3085 92) 124),(R (R Z4738 u76 76) u90 90)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6388,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z2185 u108 108),Z3498,(R (R (R Z4975 u56 56) u76 76) u120 120)⟩,⟨⟨Z1160,(R (R Z7194 u16 16) u80 80),Z1160,Z1160⟩,(R u109 (R u103 Z2419 103) 109),Z3820,Z5182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5261 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1233 84),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u84 Z1233 84),(R u84 Z1233 84)⟩,(R u49 Z2500 49),Z3881⟩,⟨⟨(R u102 Z286 102),(R Z5612 u90 90),(R u102 Z286 102),(R u102 Z286 102)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2720 113),(R Z4451 u90 90)⟩,⟨⟨Z512,(R Z6076 u108 108),Z512,Z512⟩,(R u102 (R Z1971 u101 101) 102),Z3255,Z4819⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),(R Z6636 u108 108),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,Z2249,Z3613,(R (R (R Z5038 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5436 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1473 29),(R (R Z7432 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2523 49),(R (R Z4070 u76 76) u90 90)⟩,⟨⟨(R u103 Z333 103),(R (R (R Z5689 u56 56) u91 91) u120 120),(R u103 Z333 103),(R u103 Z333 103)⟩,(R u102 Z1756 102),(R u49 Z2902 49),(R (R (R Z4539 u56 56) u96 96) u120 120)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z6260,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,Z2030,Z3352,(R (R Z4890 u56 56) u120 120)⟩,⟨⟨(R u29 Z1044 29),Z6842,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2318 109),Z3668,Z5109⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5521 u91 91) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1503 29),(R (R Z7466 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2576 49),(R Z4142 u91 91)⟩,⟨⟨Z363,(R (R (R Z5743 u56 56) u96 96) u120 120),Z363,Z363⟩,Z1823,Z3017,Z4674⟩,⟨⟨(R Z721 u80 80),(R (R Z6328 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,Z2151,Z3458,(R (R Z4926 u76 76) u96 96)⟩,⟨⟨Z1140,(R (R Z7073 u16 16) u80 80),Z1140,Z1140⟩,(R u109 (R u102 Z2360 102) 109),Z3764,(R (R (R Z5144 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5568 u56 56) u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u29 Z1565 29),(R Z7511 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2614 113),Z4315⟩,⟨⟨(R u65 Z441 65),Z5956,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1845,(R u124 (R u92 Z3096 92) 124),(R Z4744 u76 76)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6424 u108 108),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2192,Z3506,(R (R Z4990 u76 76) u90 90)⟩,⟨⟨Z1172,(R (R Z7199 u16 16) u80 80),Z1172,Z1172⟩,(R u109 (R u103 Z2423 103) 109),Z3842,Z5208⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5267 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z7415 u16 16) u80 80),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,(R u113 Z2507 113),Z3886⟩,⟨⟨Z290,(R (R (R Z5634 u56 56) u90 90) u120 120),Z290,Z290⟩,(R u113 (R u65 Z1701 65) 113),(R u102 Z2770 102),(R (R Z4470 u91 91) u96 96)⟩,⟨⟨Z531,Z6104,Z531,Z531⟩,(R u102 (R Z1975 u101 101) 102),Z3263,(R Z4831 u90 90)⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),Z6696,(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,Z2260,Z3618,(R (R (R Z5047 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5450 u56 56) u91 91) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1484 93),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2527 49),(R Z4083 u76 76)⟩,⟨⟨Z340,(R (R (R Z5704 u56 56) u91 91) u120 120),Z340,Z340⟩,(R Z1787 u39 39),(R u113 Z2939 113),(R (R Z4574 u56 56) u120 120)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z6301 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u103 (R u102 Z2057 102) 103),Z3373,(R Z4906 u76 76)⟩,⟨⟨(R u93 Z1082 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2324 109),Z3722,(R Z5117 u90 90)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5528 u56 56) u91 91) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u49 Z2586 49),(R (R Z4175 u56 56) u120 120)⟩,⟨⟨Z372,(R (R Z5770 u56 56) u120 120),Z372,Z372⟩,Z1827,(R Z3024 u60 60),Z4691⟩,⟨⟨(R Z747 u16 16),(R (R Z6344 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2159,Z3464,(R (R (R Z4933 u56 56) u76 76) u120 120)⟩,⟨⟨Z1145,(R (R Z7078 u16 16) u80 80),Z1145,Z1145⟩,(R u45 Z2383 45),Z3773,(R (R Z5153 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5577 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1569 29),(R Z7677 u64 64),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2626,Z4343⟩,⟨⟨Z471,Z5992,Z471,Z471⟩,Z1856,(R u109 (R u93 Z3151 93) 109),(R Z4755 u90 90)⟩,⟨⟨(R Z906 u20 20),Z6536,(R Z906 u20 20),(R Z906 u20 20)⟩,Z2205,Z3546,(R (R (R (R Z4998 u56 56) u76 76) u91 91) u120 120)⟩,⟨⟨Z1190,(R (R Z7293 u16 16) u80 80),Z1190,Z1190⟩,(R (R Z2459 u16 16) u64 64),Z3854,Z5230⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16868 ok16868)
