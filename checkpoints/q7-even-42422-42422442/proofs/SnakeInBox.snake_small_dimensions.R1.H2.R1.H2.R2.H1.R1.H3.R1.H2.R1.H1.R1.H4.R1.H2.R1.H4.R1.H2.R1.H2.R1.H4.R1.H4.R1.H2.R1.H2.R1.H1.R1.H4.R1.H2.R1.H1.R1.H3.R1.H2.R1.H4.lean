import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s31775 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 17181491270) (lf 57349)) (node (lf 1400995) (lf 1144030864524427348) (lf 1400995) (lf 1400995)) (node (lf 12953559213) (lf 8264961095818015064110) (lf 12953559213) (lf 12953559213)) (node (lf 7047258149) (lf 107761266884616) (lf 7047258149) (lf 7047258149))) (node (node (lf 13356032135) (lf 756694357259911184) (lf 9076626837863919976486) (lf 13356032135)) (node (lf 128104447402149) (lf 7084369458605781860368) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466154191170060422) (lf 891797947497889800) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735087) (lf 9003056017858387312648) (lf 8523735087) (lf 8523735087))) (node (node (lf 139279) (lf 783712101566103580) (lf 1153035866970128452) (lf 139279)) (node (lf 4362461201) (lf 9371810764144247308312) (lf 4362461201) (lf 4362461201)) (node (lf 6510223433) (lf 1098963531296833558) (lf 6510223433) (lf 6510223433)) (node (lf 135805189939383) (lf 8560036925811680657422) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47832447000599) (lf 819750800632234030) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322647) (lf 9371729708147047514152) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348809) (lf 108862053744710) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326217) (lf 9076545764274534137878) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597575) (lf 3293529) (lf 135255768875116) (lf 1597575)) (node (lf 6641602578041397330052) (lf 6715299469142098378768) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 516143) (lf 8264961099116549947444) (lf 516143) (lf 516143)) (node (lf 9003074085041038983332) (lf 9002749773083725561864) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 92918464454791) (lf 954852740864573456) (lf 1153035864956862502) (lf 92918464454791)) (node (lf 11745468587) (lf 9371900831738748370960) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745221) (lf 882790748511567884) (lf 57730333745221) (lf 57730333745221)) (node (lf 893009) (lf 91268860657676) (lf 893009) (lf 893009))) (node (node (lf 5435957263) (lf 963877533110681628) (lf 1062958370959065158) (lf 5435957263)) (node (lf 12148170899) (lf 6715389547731715719196) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 15838961772) (lf 14430150867) (lf 14430150867)) (node (lf 1040507) (lf 1107963581578280974) (lf 1040507) (lf 1040507))) (node (node (lf 7896026202252887867526) (lf 878307492533633076) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339638497305) (lf 9371846801737359360040) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728715) (lf 135250333057112) (lf 1728715) (lf 1728715)) (node (lf 3440925) (lf 140747555405846) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3211625) (lf 7231952429390097743908) (lf 4630683653)) (node (lf 127005875314855) (lf 8264843985735028801552) (lf 127005875314855) (lf 127005875314855)) (node (lf 140750441922744) (lf 8265006136212335362102) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040911047) (lf 828737104132898824) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454317793297612932) (lf 878294296514854936) (lf 1153029269094957112) (lf 7379454317793297612932)) (node (lf 103915460010125) (lf 6715371531134182948888) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035209) (lf 828747553117241358) (lf 128107132035209) (lf 128107132035209)) (node (lf 2007283) (lf 7305793435686459179020) (lf 2007283) (lf 2007283))) (node (node (lf 12013707411) (lf 954855490918711336) (lf 8781713142954398154832) (lf 12013707411)) (node (lf 99517816152213) (lf 9371756723147742019612) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400518164) (lf 1098968479434702884) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141304358887647) (lf 6789149498030877360148) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10330573028832560971784) (lf 954863187500105782) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101716973658265) (lf 8264952087519248678956) (lf 101716973658265) (lf 101716973658265)) (node (lf 193520556769360) (lf 6124949611188743929864) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227943) (lf 108862791794726) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 1071946878650351652) (lf 2617319431)) (node (lf 7046766631) (lf 7895981161854204739600) (lf 7046766631) (lf 7046766631)) (node (lf 14295834821) (lf 9371954901322555981888) (lf 14295834821) (lf 14295834821)) (node (lf 15906726091) (lf 891787498916200456) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049483) (lf 900827138058944536) (lf 140749837107256) (lf 95118293049483)) (node (lf 131404458746023) (lf 7822203197156533583896) (lf 131404458746023) (lf 131404458746023)) (node (lf 15906414733) (lf 891797948303196180) (lf 15906414733) (lf 15906414733)) (node (lf 13798732086116386390070) (lf 91268994875406) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 99516071190661) (lf 878307491996762156) (lf 1153055660998295662) (lf 99516071190661)) (node (lf 65424767508519) (lf 9371900838335818137628) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104419557713788950) (lf 936849887965347896) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17248821441) (lf 1153052356423565332) (lf 17248821441) (lf 17248821441))) (node (node (lf 1279072875734867980) (lf 1144019869408149568) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1548443) (lf 9371846803936382615596) (lf 1548443) (lf 1548443)) (node (lf 1892581) (lf 81372987424776) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 17181376568) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3391829) (lf 135253889826896) (lf 155655)) (node (lf 88253503491431971867082756) (lf 1008923977362178134) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685058205) (lf 7896071250339426730030) (lf 12685058205) (lf 12685058205)) (node (lf 7852564517) (lf 127552476479496) (lf 7852564517) (lf 7852564517))) (node (node (lf 40133852209157) (lf 783715955024183312) (lf 8781532975879558823974) (lf 40133852209157)) (node (lf 101716168319113) (lf 8264961079325340647440) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964805) (lf 1062934733338279944) (lf 48933166964805) (lf 48933166964805)) (node (lf 1144045712696983726) (lf 1153051256106614792) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 783705509597364358) (lf 819744752848519196) (lf 1098986069003272260) (lf 783705509597364358)) (node (lf 3020234769) (lf 9371900836136794882072) (lf 3020234769) (lf 3020234769)) (node (lf 6510223377) (lf 11006861348) (lf 6510223377) (lf 6510223377)) (node (lf 16577896633) (lf 882783598196326414) (lf 16577896633) (lf 16577896633))) (node (node (lf 5838921751) (lf 900815593925050414) (lf 5838921751) (lf 5838921751)) (node (lf 9076626847213796245654) (lf 7084369471799921393704) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332377) (lf 1098987171132375110) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 9076626829067826954262) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3440987) (lf 17181818990) (lf 1335443)) (node (lf 8412526040113556504708) (lf 7895891089861657165840) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 8265006135112823734324) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 7305658325498614562824) (lf 7047274567) (lf 7047274567))) (node (node (lf 110512261111943) (lf 963849490866397200) (lf 1098969576328855590) (lf 110512261111943)) (node (lf 15772016811) (lf 6198808653873847435288) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852041) (lf 1044920335097200652) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577896691) (lf 9395961868) (lf 16577896691) (lf 16577896691))) (node (node (lf 5435957257) (lf 1144003926019784732) (lf 1153049061244076102) (lf 5435957257)) (node (lf 16308920467) (lf 8264916049926136627228) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 16510050422) (lf 14430134419) (lf 14430134419)) (node (lf 16443613373) (lf 90169885884436) (lf 16443613373) (lf 16443613373))) (node (node (lf 13745439023113) (lf 954870335466537012) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107974313) (lf 8265105207707556298792) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321749) (lf 1071984265065775208) (lf 6510321749) (lf 6510321749)) (node (lf 3440927) (lf 101166076067876) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3375473) (lf 8707691955289546227748) (lf 11074084997)) (node (lf 6715398561535624495238) (lf 7084306408210998558736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 581699) (lf 9371846809433940754486) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 9002839845076273135624) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 783715955561054232) (lf 8781541992974418231352) (lf 1006739467)) (node (lf 1062952877763674276) (lf 7895963151853741735960) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044949476249747592) (lf 85221681332238) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16443662517) (lf 1071933684510818316) (lf 16443662517) (lf 16443662517))) (node (node (lf 46731190542357) (lf 963877533915988008) (lf 140753058463832) (lf 46731190542357)) (node (lf 134702591025301) (lf 9371765730346996776988) (lf 134702591025301) (lf 134702591025301)) (node (lf 134154714497220) (lf 882796796832153638) (lf 134154714497220) (lf 134154714497220)) (node (lf 1153061708850118846) (lf 7231952420594004721684) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 101715094446217) (lf 1008913531129298998) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526441) (lf 7822239236948668891180) (lf 12953526441) (lf 12953526441)) (node (lf 17181712606) (lf 630578720528236552) (lf 17181712606) (lf 17181712606)) (node (lf 3391797) (lf 134151559610406) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617434119) (lf 3383707) (lf 8707908128071660404772) (lf 2617434119)) (node (lf 3825541157) (lf 6715398548333900709904) (lf 3825541157) (lf 3825541157)) (node (lf 14295801989) (lf 9371954905720602493000) (lf 14295801989) (lf 14295801989)) (node (lf 1941739) (lf 1153030365385375752) (lf 1941739) (lf 1941739))) (node (node (lf 95117487743109) (lf 963859940656201752) (lf 9076870042139403075640) (lf 95117487743109)) (node (lf 1071961176664260774) (lf 7084360455804573614104) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 129755929673868) (lf 1062934734143586324) (lf 129755929673868) (lf 129755929673868)) (node (lf 16577880279) (lf 114358739402766) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670533) (lf 954857684640227372) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307581975) (lf 7084324435803647606824) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 1107986673805738040) (lf 135804653068487) (lf 135804653068487)) (node (lf 3219847) (lf 130851950936086) (lf 3219847) (lf 3219847))) (node (node (lf 103364630364300) (lf 963880282359513160) (lf 103364630364300) (lf 103364630364300)) (node (lf 1466539) (lf 8265105209906579554348) (lf 1466539) (lf 1466539)) (node (lf 1876131) (lf 8707529810309797806088) (lf 1876131) (lf 1876131)) (node (lf 3522881) (lf 127556503011396) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 15972810840) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 1144037461594194016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548445) (lf 7896107279136445759534) (lf 1548445) (lf 1548445)) (node (lf 15638241477) (lf 135249057988616) (lf 15638241477) (lf 15638241477))) (node (node (lf 40134926082057) (lf 878300893047848976) (lf 8707755006783841157158) (lf 40134926082057)) (node (lf 828755251310133384) (lf 7896071233846752313360) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874311) (lf 140747891343368) (lf 57729796874311) (lf 57729796874311)) (node (lf 1144045712696983726) (lf 5460875833932270125068) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95667176464518) (lf 864776894858919964) (lf 9003074065242245660740) (lf 95667176464518)) (node (lf 368657) (lf 6420223628153316507676) (lf 368657) (lf 368657)) (node (lf 6510223377) (lf 13154607172) (lf 6510223377) (lf 6510223377)) (node (lf 17248985321) (lf 891790797451083790) (lf 17248985321) (lf 17248985321))) (node (node (lf 100615582834823) (lf 1008901984982138926) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558581) (lf 7379562412976084877352) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691760790363645214744) (lf 1044949473161969744) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162391) (lf 7674737329858134196246) (lf 3162391) (lf 3162391)))) (node (node (node (lf 872488965) (lf 3375457) (lf 6789149506826970382372) (lf 872488965)) (node (lf 88859811120685952419553314) (lf 6346382602065745772560) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17114325167) (lf 9371846808334429126708) (lf 17114325167) (lf 17114325167)) (node (lf 7986798663) (lf 8707610875103090622472) (lf 7986798663) (lf 7986798663))) (node (node (lf 110512261111941) (lf 1008913528579162128) (lf 9076843010646034153510) (lf 110512261111941)) (node (lf 7315234859) (lf 6715317487938654404632) (lf 7315234859) (lf 7315234859)) (node (lf 128106595147973) (lf 1107970729880502284) (lf 128106595147973) (lf 128106595147973)) (node (lf 1108019665060905138) (lf 135249326424076) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 114908697043081) (lf 878296496611885096) (lf 1044949469739286608) (lf 114908697043081)) (node (lf 31339638579221) (lf 7084333436405832597532) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610181) (lf 747687708499165220) (lf 64327403610181) (lf 64327403610181)) (node (lf 17181802684) (lf 108861583835156) (lf 17181802684) (lf 17181802684))) (node (node (lf 48929945346057) (lf 1008905279020490804) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288719513) (lf 7379481350381815316524) (lf 106115288719513) (lf 106115288719513)) (node (lf 17114603743) (lf 1099008061853302892) (lf 17114603743) (lf 17114603743)) (node (lf 3178789) (lf 127554355527716) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3277173) (lf 882795692824231972) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 8264898028930557345808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 7896107289032050409536) (lf 1630403) (lf 1630403)) (node (lf 13282128667113555558440) (lf 7674728314962298044424) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7453250302387237781643) (lf 819744752580083736) (lf 8560226100085774745656) (lf 7453250302387237781643)) (node (lf 1433647) (lf 6715389545532692463640) (lf 1433647) (lf 1433647)) (node (lf 1663115) (lf 1107970730014720014) (lf 1663115) (lf 1663115)) (node (lf 16443547861) (lf 1153055654421626892) (lf 16443547861) (lf 16443547861))) (node (node (lf 86321931657363) (lf 1144021519011135528) (lf 1108016358136594520) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 8265006121918684200988) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134154714382484) (lf 1044926383417786406) (lf 134154714382484) (lf 134154714382484)) (node (lf 2105599) (lf 8781541973183208931348) (lf 2105599) (lf 2105599))) (node (node (lf 101165338640520) (lf 954868685058244672) (lf 101165338640520) (lf 101165338640520)) (node (lf 516157) (lf 7379562415175108132908) (lf 516157) (lf 516157)) (node (lf 942181) (lf 78074452492296) (lf 942181) (lf 942181)) (node (lf 3178809) (lf 108863999754296) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 7231952430489609371686) (lf 10134560903)) (node (lf 57728185999397) (lf 7895990169053459496976) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217821732469624815622) (lf 698139315229851656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676909) (lf 1153035862943596552) (lf 15906676909) (lf 15906676909))) (node (node (lf 11611021453) (lf 1008913529116033048) (lf 8560181070686570725444) (lf 11611021453)) (node (lf 8781505959233624260750) (lf 7084369463003828371480) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449747471) (lf 738675561106538518) (lf 7449747471) (lf 7449747471)) (node (lf 17114783927) (lf 134149948997646) (lf 17114783927) (lf 17114783927))) (node (node (lf 7822230220957885309074) (lf 963877534184423468) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730988573316399126) (lf 8264916056523206393896) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 999917328870719638) (lf 107762542116932) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3350935) (lf 738672808166719510) (lf 3350935) (lf 3350935))) (node (node (lf 19193643022) (lf 1144024264971190339) (lf 19193643022) (lf 19193643022)) (node (lf 1548349) (lf 7084360467899201519662) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 7231799291609604079624) (lf 1892515) (lf 1892515)) (node (lf 3227973) (lf 17181474884) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 130857453863016) (lf 1597573)) (node (lf 99517145063557) (lf 6198790635077291409424) (lf 99517145063557) (lf 99517145063557)) (node (lf 532543) (lf 9371909855430677545006) (lf 532543) (lf 532543)) (node (lf 15906676901) (lf 7305649318299359805448) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760605869319544422404) (lf 878307490117713936) (lf 1153030367398641702) (lf 79791760605869319544422404)) (node (lf 1044936279962468488) (lf 7896107262643771342864) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259986953) (lf 10403020812) (lf 57729259986953) (lf 57729259986953)) (node (lf 909417) (lf 1152999579327774732) (lf 909417) (lf 909417))) (node (node (lf 1140973581) (lf 954848888547205148) (lf 8560226107782356140102) (lf 1140973581)) (node (lf 532497) (lf 8264898035527627112476) (lf 532497) (lf 532497)) (node (lf 123709085524113) (lf 13959913552) (lf 123709085524113) (lf 123709085524113)) (node (lf 140753999134952) (lf 8560226076996030562318) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 118209782145159) (lf 1144009973803499566) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558553) (lf 9371810772940340330536) (lf 35737953558553) (lf 35737953558553)) (node (lf 1558312547454173258) (lf 1107999867945271376) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 3424537) (lf 9076734915458884042774) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 8707610890496253411364) (lf 1409392645)) (node (lf 100617059377319) (lf 7084252365015470014480) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115624304824) (lf 9371909858729212428340) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577798375) (lf 1153012773199069192) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261243017) (lf 734172511369134104) (lf 1153052357631524902) (lf 110512261243017)) (node (lf 7315234853) (lf 7895909108658213191704) (lf 7315234853) (lf 7315234853)) (node (lf 128106595147913) (lf 10403037198) (lf 128106595147913) (lf 128106595147913)) (node (lf 1675403390463148084) (lf 8560036924712169029644) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 114358941237384) (lf 864783498371137576) (lf 140751447720016) (lf 114358941237384)) (node (lf 64324987297813) (lf 7379508363183486566428) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 90170356072484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1720444884832141374) (lf 134150351650836) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 48932092846101) (lf 864791194952532022) (lf 48932092846101) (lf 48932092846101)) (node (lf 12416639129) (lf 9371729710346070769708) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401323098192) (lf 1108019659154571380) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3309861) (lf 135250937036836) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7231862348606289805445) (lf 3277175) (lf 9076689887159191650340) (lf 7231862348606289805445)) (node (lf 22542605918217) (lf 6715389541134645952528) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953868501719538221060) (lf 8265096213702441074752) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638241449) (lf 8781532959386884407304) (lf 15638241449) (lf 15638241449))) (node (node (lf 9887652990688889487364) (lf 864774695835664408) (lf 1062950674377670712) (lf 9887652990688889487364)) (node (lf 61026049777679) (lf 9371720692151699734552) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906463941) (lf 738675560972320788) (lf 15906463941) (lf 15906463941)) (node (lf 16443416757) (lf 675618015336906766) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108525670547) (lf 878300894926897196) (lf 8781713156148537688168) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 8265042150715703230492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 1107976778201088038) (lf 65426915254295) (lf 65426915254295)) (node (lf 17249067201) (lf 1071938082557329428) (lf 17249067201) (lf 17249067201))) (node (node (lf 1269899) (lf 963875879145463872) (lf 1269899) (lf 1269899)) (node (lf 11585104751533025017898) (lf 9371810775139363586092) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 843843) (lf 7305550239107557474312) (lf 843843) (lf 843843)) (node (lf 3391803) (lf 129754720993336) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 684626312694005776) (lf 8560118003799113007142) (lf 11208351879)) (node (lf 7046766601) (lf 7822230214356251344912) (lf 7046766601) (lf 7046766601)) (node (lf 127008023044231) (lf 738675560167014408) (lf 127008023044231) (lf 127008023044231)) (node (lf 909419) (lf 1098953083654438920) (lf 909419) (lf 909419))) (node (node (lf 11611119757) (lf 878294296783290396) (lf 9076689904751377694788) (lf 11611119757)) (node (lf 385069) (lf 7379562404179991855128) (lf 385069) (lf 385069)) (node (lf 1504246260973486094) (lf 936833944711200790) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 140204310421719) (lf 738668410120208398) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1237015) (lf 1144008874291871788) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 7379481348182792060968) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1098986071620747332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178761) (lf 7674593214670058078230) (lf 3178761) (lf 3178761))) (node (node (lf 352291) (lf 963886881576763476) (lf 352291) (lf 352291)) (node (lf 4094074925) (lf 9371756733043346669614) (lf 4094074925) (lf 4094074925)) (node (lf 1990819) (lf 1153003977105915912) (lf 1990819) (lf 1990819)) (node (lf 3162439) (lf 129755660517446) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 13959364688) (lf 155653)) (node (lf 1466531) (lf 1144030862041055299) (lf 1466531) (lf 1466531)) (node (lf 12953559197) (lf 9371765740242601426990) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 108860778528776) (lf 7315693637) (lf 7315693637))) (node (node (lf 7305658333200028598407) (lf 878294295977984016) (lf 7305793449980110340134) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 7379517363785671557136) (lf 101716168335497) (lf 101716168335497)) (node (lf 1035945575395639430) (lf 936833943771676680) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140203773485231) (lf 9076842994153359736840) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 385039) (lf 878297595318222876) (lf 1044942872669519940) (lf 385039)) (node (lf 532527) (lf 7822320290746845429784) (lf 532527) (lf 532527)) (node (lf 663625) (lf 1107970730551590934) (lf 663625) (lf 663625)) (node (lf 9372058511608756486326) (lf 9002839848374808018958) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3691175955) (lf 864786796906020910) (lf 3691175955) (lf 3691175955)) (node (lf 7010591510958326464662) (lf 6715425583125804515368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 1044943975603830854) (lf 53332287348761) (lf 53332287348761)) (node (lf 3457291) (lf 7674674279463350894614) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1204363) (lf 3342681) (lf 17181802604) (lf 1204363)) (node (lf 8412526040113757855906) (lf 7084234350616960499728) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341871) (lf 9371765743541136310324) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 1153011673687425032) (lf 1892455) (lf 1892455))) (node (node (lf 110510650499207) (lf 954842291477438480) (lf 1044926379995103270) (lf 110510650499207)) (node (lf 11611234443) (lf 8265105194513416765456) (lf 11611234443) (lf 11611234443)) (node (lf 48933166948361) (lf 891797947766325260) (lf 48933166948361) (lf 48933166948361)) (node (lf 860241) (lf 101164465455116) (lf 860241) (lf 860241))) (node (node (lf 1140957193) (lf 1008895937198424092) (lf 1071965570348023878) (lf 1140957193)) (node (lf 16308936883) (lf 7084324429206577840156) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 15973179502) (lf 16309199059) (lf 16309199059)) (node (lf 1007731) (lf 140747018534926) (lf 1007731) (lf 1007731))) (node (node (lf 963870386017198214) (lf 900818886352986164) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 35737953443865) (lf 7896161319033439420456) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728667) (lf 17181139032) (lf 1728667) (lf 1728667)) (node (lf 3522845) (lf 8707908120375079010326) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3260777) (lf 7305739405685070168100) (lf 4630814725)) (node (lf 127004935774343) (lf 9371648630159615164432) (lf 127004935774343) (lf 127004935774343)) (node (lf 140750441906360) (lf 9371810780636921724982) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040911015) (lf 8560117987306438590472) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454317793767399558) (lf 774708756306296856) (lf 7674737348549831868472) (lf 7379454317793767399558)) (node (lf 130304812884133) (lf 7084306412609045069848) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044949476249747652) (lf 882790748645785614) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16443662549) (lf 8560172032700990390284) (lf 16443662549) (lf 16443662549))) (node (node (lf 7748434236364146507923) (lf 954855485616971816) (lf 1153055658985029712) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 7084369465202851627036) (lf 103916265447589) (lf 103916265447589)) (node (lf 117112149942421) (lf 1107975678689460260) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304358887615) (lf 747678907909849108) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 84122774184073) (lf 954870335600754742) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622761) (lf 9371756731943835041836) (lf 12416622761) (lf 12416622761)) (node (lf 141302345490641) (lf 6789032397843495747592) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260711) (lf 11140792358) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 1098968476817227812) (lf 4764803079)) (node (lf 31338833174537) (lf 8264916043329066860560) (lf 31338833174537) (lf 31338833174537)) (node (lf 15369576645) (lf 7896161336625625464904) (lf 15369576645) (lf 15369576645)) (node (lf 16040943819) (lf 8560181037701221892104) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246859) (lf 954852741401444376) (lf 8707908139066776682552) (lf 10537246859)) (node (lf 131403384938639) (lf 8264925054926368129048) (lf 131403384938639) (lf 131403384938639)) (node (lf 129756332376260) (lf 936833944576983060) (lf 129756332376260) (lf 129756332376260)) (node (lf 13798700558169410289718) (lf 101164599672846) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117108257235077) (lf 900814494413422636) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424767508503) (lf 9371909845535072895004) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104419007622332438) (lf 101165472350264) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248821441) (lf 101165136543766) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914386137229) (lf 1144019866924638272) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564851) (lf 7896161321232462676012) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 6124985639985762959368) (lf 1925349) (lf 1925349)) (node (lf 3375425) (lf 108864805060676) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548871) (lf 3424597) (lf 17181573200) (lf 548871)) (node (lf 88255274414894044227608610) (lf 1144031964036055126) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1548469) (lf 8265006131814288850990) (lf 1548469) (lf 1548469)) (node (lf 6778560549) (lf 129751499767816) (lf 6778560549) (lf 6778560549))) (node (node (lf 22541666230281) (lf 878297594512916496) (lf 1153029267886997542) (lf 22541666230281)) (node (lf 128105521160357) (lf 9371765723749927010320) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 1071941932593037320) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407344877742) (lf 1153052355618258952) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 79174434898054) (lf 819740898585133084) (lf 140750642413636) (lf 79174434898054)) (node (lf 368681) (lf 9371909843336049639448) (lf 368681) (lf 368681)) (node (lf 663569) (lf 11141341222) (lf 663569) (lf 663569)) (node (lf 17249001705) (lf 8560172033800502018062) (lf 17249001705) (lf 17249001705))) (node (node (lf 84023517546404981246148614) (lf 900815587818102830) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 7379517376979811090472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972287513) (lf 1107994370387132486) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293453) (lf 1153022669743390742) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3490139) (lf 135256305746036) (lf 1597587)) (node (lf 1368103) (lf 8264825971336519286800) (lf 1368103) (lf 1368103)) (node (lf 17114341567) (lf 9371810779537410097204) (lf 17114341567) (lf 17114341567)) (node (lf 7047274535) (lf 7674593206973476683784) (lf 7047274535) (lf 7047274535))) (node (node (lf 84122371432581) (lf 963877532305375248) (lf 1107976775717814310) (lf 84122371432581)) (node (lf 1417261) (lf 6346382606463792283672) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 1062934733606715404) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443662547) (lf 127552744914956) (lf 16443662547) (lf 16443662547))) (node (node (lf 79724190736521) (lf 1144000075715338268) (lf 1153052359779008582) (lf 79724190736521)) (node (lf 8929043885775664726162) (lf 9371720694350722990108) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309182611) (lf 16509788278) (lf 16309182611) (lf 16309182611)) (node (lf 17181868268) (lf 91269397528596) (lf 17181868268) (lf 17181868268))) (node (node (lf 31337759301653) (lf 963869287243235380) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107974297) (lf 6641611587432091074604) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321693) (lf 1099005862830047336) (lf 6510321693) (lf 6510321693)) (node (lf 3473695) (lf 108862657576996) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 9002839860469435924516) (lf 13221568645)) (node (lf 8486322024707362447522) (lf 7379454313390888255504) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 614467) (lf 9371900852629469298742) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 9076626821371245559816) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9814001136676590682123) (lf 783709902542848024) (lf 9002902921859335503928) (lf 9814001136676590682123)) (node (lf 1062944631225090188) (lf 8264898033328603856920) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044949476249731208) (lf 1044920335231418382) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2007269) (lf 140746884317196) (lf 2007269) (lf 2007269))) (node (node (lf 46732801155093) (lf 1008898681950724136) (lf 1071986461069115480) (lf 46732801155093)) (node (lf 103915996881045) (lf 7379562406379015110684) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112082825364) (lf 891803996086911014) (lf 117112082825364) (lf 117112082825364)) (node (lf 1153061708849987774) (lf 828743701202665492) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 84122707067016) (lf 1144014369366499382) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953526425) (lf 7896026213243641315372) (lf 12953526425) (lf 12953526425)) (node (lf 140752589668560) (lf 8559919828922833928200) (lf 140752589668560) (lf 140752589668560)) (node (lf 3424565) (lf 135251071254566) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764917767) (lf 3408255) (lf 8781695104366632828964) (lf 4764917767)) (node (lf 2751766537) (lf 7084333429808762830864) (lf 2751766537) (lf 2751766537)) (node (lf 8412670170696942895236) (lf 9371909876321398472788) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726061) (lf 936823495189987336) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731940485) (lf 963853888912908312) (lf 9076897063737167347768) (lf 9731940485)) (node (lf 1071952929991475342) (lf 7379508360984463310872) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 129756332327052) (lf 1071941933398343700) (lf 129756332327052) (lf 129756332327052)) (node (lf 16577880247) (lf 9530179598) (lf 16577880247) (lf 16577880247))) (node (node (lf 117110136348821) (lf 954870334929666092) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633159703) (lf 7379472340983537303592) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 140749837656120) (lf 122609976533143) (lf 122609976533143)) (node (lf 3285391) (lf 135249997512726) (lf 3285391) (lf 3285391))) (node (node (lf 846763051944411276) (lf 963880277192015939) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466523) (lf 9371909854331165917228) (lf 1466523) (lf 1466523)) (node (lf 1925351) (lf 8781316786604770230280) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 130855037943876) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 16375513176) (lf 1138821)) (node (lf 99517413531813) (lf 1144037459110920259) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564735) (lf 9371846805035894243374) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 17180983304) (lf 15638241445) (lf 15638241445))) (node (node (lf 79790579942186610048679940) (lf 878301992559493136) (lf 8781541983078813581350) (lf 79790579942186610048679940)) (node (lf 1044936279962468516) (lf 8265006115321614434320) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535120453641) (lf 698136016963354636) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976937) (lf 78074720927756) (lf 7449976937) (lf 7449976937))) (node (node (lf 95667109314694) (lf 878307490923020316) (lf 1153051260133146692) (lf 95667109314694)) (node (lf 4362412049) (lf 7084306414808068325404) (lf 4362412049) (lf 4362412049)) (node (lf 15101206729) (lf 13154345028) (lf 15101206729) (lf 15101206729)) (node (lf 17248985273) (lf 8560181040999756775438) (lf 17248985273) (lf 17248985273))) (node (node (lf 118207768879239) (lf 1008901980485607470) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813353) (lf 7822284270745919422504) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691792317210304249880) (lf 1062963871671484496) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3277079) (lf 8560181045397803286550) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 7305658340891777351716) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 6420169578360718196752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1144019871287656622) (lf 7896161325630509187124) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7986798631) (lf 8781397851398063046664) (lf 7986798631) (lf 7986798631))) (node (node (lf 92919001391241) (lf 1144003925214478352) (lf 1153049059096592422) (lf 92919001391241)) (node (lf 24741897609229) (lf 7084252369413516525592) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 140747891376140) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007157) (lf 17181016076) (lf 2007157) (lf 2007157))) (node (node (lf 79724123619464) (lf 783718705078321192) (lf 1062963868517204048) (lf 79724123619464)) (node (lf 31339638464533) (lf 7822203199355556839452) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 828752501791981604) (lf 48933972254741) (lf 48933972254741)) (node (lf 16376496316) (lf 9932832788) (lf 16376496316) (lf 16376496316))) (node (node (lf 48932092846103) (lf 1008913530995081268) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953526455) (lf 7822203208151649861676) (lf 12953526455) (lf 12953526455)) (node (lf 17114587351) (lf 1099009161364930670) (lf 17114587351) (lf 17114587351)) (node (lf 3195173) (lf 129753378816036) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3309941) (lf 8707745998485074772004) (lf 11074183301)) (node (lf 1384489) (lf 9371702673355143708688) (lf 1384489) (lf 1384489)) (node (lf 1663171) (lf 8265042170506912530496) (lf 1663171) (lf 1663171)) (node (lf 15638257865) (lf 882780299661443080) (lf 15638257865) (lf 15638257865))) (node (node (lf 1155085) (lf 819738699561877528) (lf 8781587028970692018232) (lf 1155085)) (node (lf 3154436111) (lf 7084324427007554584600) (lf 3154436111) (lf 3154436111)) (node (lf 14027415749) (lf 140747891392526) (lf 14027415749) (lf 14027415749)) (node (lf 16443416757) (lf 81373390077966) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516071190675) (lf 783720904101576748) (lf 140753461166168) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 9371810766343270563868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1062940781927301158) (lf 1761367) (lf 1761367)) (node (lf 17249067233) (lf 1153030366190682132) (lf 17249067233) (lf 17249067233))) (node (node (lf 101165338624136) (lf 954868679756505152) (lf 101165338624136) (lf 101165338624136)) (node (lf 499763) (lf 7822284272944942678060) (lf 499763) (lf 499763)) (node (lf 827459) (lf 6051171642093026263048) (lf 827459) (lf 827459)) (node (lf 3211577) (lf 114361557975096) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 7305739406784581795878) (lf 11208302727)) (node (lf 57727112224777) (lf 8264925050528321617936) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 698140414741495816) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676909) (lf 1044909887320686600) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049477) (lf 1143997876692082712) (lf 8707755023276515573828) (lf 95118293049477)) (node (lf 3154485289) (lf 7822239225953552613400) (lf 3154485289) (lf 3154485289)) (node (lf 5033746447) (lf 747682760361295894) (lf 5033746447) (lf 5033746447)) (node (lf 16577781975) (lf 135249460641806) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230218758660702340) (lf 1008900885470511148) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107957927) (lf 9371720700947792756776) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 1044942876092203076) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3449251) (lf 8560027923010472411158) (lf 3449251) (lf 3449251))) (node (node (lf 157234323701774) (lf 1144024269602144328) (lf 157234323701774) (lf 157234323701774)) (node (lf 4362575925) (lf 7822230230848925761582) (lf 4362575925) (lf 4362575925)) (node (lf 1925315) (lf 675614716802023432) (lf 1925315) (lf 1925315)) (node (lf 3260741) (lf 114362497499206) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3178841) (lf 135255500439656) (lf 1138823)) (node (lf 125905424130181) (lf 6346364587667236257808) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523358271) (lf 9371954891426951331886) (lf 8523358271) (lf 8523358271)) (node (lf 16443547845) (lf 738665111585325064) (lf 16443547845) (lf 16443547845))) (node (node (lf 79791760605869320014209030) (lf 900809545336029200) (lf 936839987864404006) (lf 79791760605869320014209030)) (node (lf 1044936279962452104) (lf 8265042144118633463824) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933703852101) (lf 738675560435449868) (lf 48933703852101) (lf 48933703852101)) (node (lf 909393) (lf 81373255860236) (lf 909393) (lf 909393))) (node (node (lf 44531361898509) (lf 954870333855924252) (lf 9076734941847163109446) (lf 44531361898509)) (node (lf 1466419) (lf 9371702679952213475356) (lf 1466419) (lf 1466419)) (node (lf 123159329702032) (lf 1269848) (lf 123159329702032) (lf 123159329702032)) (node (lf 140753999134904) (lf 1044913185855569934) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 819738705199775878) (lf 1144021519413788718) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 31339772715033) (lf 7822320299542938452008) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827027) (lf 140751448268880) (lf 1827027) (lf 1827027)) (node (lf 3522841) (lf 1153035863883120662) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 8781397866791225835556) (lf 2483134469)) (node (lf 96218610196615) (lf 7379400270195359711248) (lf 96218610196615) (lf 96218610196615)) (node (lf 1153027620231151800) (lf 7379562420672666271798) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257863) (lf 7231952413996934955016) (lf 15638257863) (lf 15638257863))) (node (node (lf 6198790635083801870468) (lf 702645109250031640) (lf 9076897053841562697766) (lf 6198790635083801870468)) (node (lf 7315234829) (lf 9371648634557661675544) (lf 7315234829) (lf 7315234829)) (node (lf 128107132035269) (lf 9530466318) (lf 128107132035269) (lf 128107132035269)) (node (lf 13724904574675183108148) (lf 1153012773467504652) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 114358941221000) (lf 878307491728326696) (lf 8707908152260916215888) (lf 114358941221000)) (node (lf 93089501971846011145191444) (lf 7822230220953321111580) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762089264516544363790356) (lf 1044925283906158628) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1720444884832075838) (lf 135249863294996) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 48932092846089) (lf 878307492667850806) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288703145) (lf 7084360466799689891884) (lf 106115288703145) (lf 106115288703145)) (node (lf 1585320401323098192) (lf 140753864188020) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326245) (lf 17181212708) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3309943) (lf 1153030367264423972) (lf 1105927)) (node (lf 57727112241189) (lf 7084324422609508073488) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940559313576148996) (lf 9371900858127027437632) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638012073) (lf 9076680864566774104072) (lf 15638012073) (lf 15638012073))) (node (node (lf 86321394720907) (lf 878307490654584856) (lf 1071957873766629432) (lf 86321394720907)) (node (lf 96218744414351) (lf 6641611576436974796824) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906513093) (lf 747682760227078164) (lf 15906513093) (lf 15906513093)) (node (lf 2023543) (lf 9076473702282449567758) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283283) (lf 819749701120606252) (lf 9003074085033454960744) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 9371846795140289593372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 140748629696550) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304358772929) (lf 140747421188116) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1286173) (lf 963877535526600768) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 7822320301741961707564) (lf 1564861) (lf 1564861)) (node (lf 843811) (lf 639585919782993928) (lf 843811) (lf 843811)) (node (lf 3473723) (lf 130854232637496) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355835527) (lf 878285499884830736) (lf 8707691956389057855526) (lf 13355835527)) (node (lf 57728185999369) (lf 7896017190651223769104) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035945575462789314) (lf 747682759421771784) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1040495) (lf 1107960283043397640) (lf 1040495) (lf 1040495))) (node (node (lf 6346382602072256233604) (lf 774708756574732316) (lf 1153030369411907652) (lf 6346382602072256233604)) (node (lf 4362461225) (lf 7822284261949826400280) (lf 4362461225) (lf 4362461225)) (node (lf 1504262754050588686) (lf 85222218203158) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 135805995245751) (lf 8560027918612425900046) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1677910035) (lf 1144008871808360492) (lf 1677910035) (lf 1677910035)) (node (lf 135802102669479) (lf 7822203205952626606120) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 1107993270875504708) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211529) (lf 747680007421476886) (lf 3211529) (lf 3211529))) (node (node (lf 417827) (lf 1008922875703066708) (lf 417827) (lf 417827)) (node (lf 4094074909) (lf 7084369475098456277038) (lf 4094074909) (lf 4094074909)) (node (lf 8929278100447367282850) (lf 90169080578056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211591) (lf 130855172161606) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 548869) (lf 3457359) (lf 127557308317776) (lf 548869)) (node (lf 1351717) (lf 1144030866671910996) (lf 1351717) (lf 1351717)) (node (lf 1581245) (lf 7379562416274619760686) (lf 1581245) (lf 1581245)) (node (lf 7315693605) (lf 114358336749576) (lf 7315693605) (lf 7315693605))) (node (node (lf 1122313) (lf 774708755769425936) (lf 882796792335859750) (lf 1122313)) (node (lf 128105521160359) (lf 7822239221555506102288) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 85221278679048) (lf 1646665) (lf 1646665)) (node (lf 140203773452463) (lf 1153049057083326472) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96216999387275) (lf 810737553593761820) (lf 1062957271447437380) (lf 96216999387275)) (node (lf 385041) (lf 9371846792941266337816) (lf 385041) (lf 385041)) (node (lf 5436416017) (lf 140747891458070) (lf 5436416017) (lf 5436416017)) (node (lf 17249001717) (lf 7305793436785970806798) (lf 17249001717) (lf 17249001717))) (node (node (lf 5838659603) (lf 878307492130979886) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651925158) (lf 7084360464600666636328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106505241) (lf 1062958374113345606) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178765) (lf 828744800714293270) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3359067) (lf 134156391448686) (lf 1335435)) (node (lf 8412490009117514285188) (lf 7379382255796850196496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1040447) (lf 7822284277342989189172) (lf 1040447) (lf 1040447)) (node (lf 7449944167) (lf 6789149491433807593480) (lf 7449944167) (lf 7449944167))) (node (node (lf 92919001325703) (lf 954870333050617872) (lf 1062940778773020710) (lf 92919001325703)) (node (lf 15772000427) (lf 9371909838938003128336) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 936833944040112140) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657385143260479568) (lf 108861046964236) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 44531361882121) (lf 1008892084880957468) (lf 140750776631366) (lf 44531361882121)) (node (lf 12282388627) (lf 7379472334386467536924) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 16375832692) (lf 14295916691) (lf 14295916691)) (node (lf 17248985325) (lf 82473304375316) (lf 17248985325) (lf 17248985325))) (node (node (lf 963870385950048390) (lf 900827139937992756) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11511025036863824265240) (lf 8265096200508301541416) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1663131) (lf 17180876888) (lf 1663131) (lf 1663131)) (node (lf 3359007) (lf 9076843001849941131286) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 828752497295687716) (lf 9463472261)) (node (lf 100617059360903) (lf 6346436645261274316816) (lf 100617059360903) (lf 100617059360903)) (node (lf 1597507) (lf 7896107283534492270646) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 8707691939896383438856) (lf 16577781959) (lf 16577781959))) (node (node (lf 7379454317793767399556) (lf 774702703288090648) (lf 891813887195267128) (lf 7379454317793767399556)) (node (lf 130303739076749) (lf 7379454317788934766616) (lf 130303739076749) (lf 130303739076749)) (node (lf 936859236700815496) (lf 891797947900542990) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16443662517) (lf 1153030365653811212) (lf 16443662517) (lf 16443662517))) (node (node (lf 1220629) (lf 954870334661230632) (lf 1062977062656868440) (lf 1220629)) (node (lf 101716973625493) (lf 7822239228152575868956) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319253) (lf 140748495478820) (lf 134704470319253) (lf 134704470319253)) (node (lf 140203773386943) (lf 8781397857995132813332) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 101715094462613) (lf 963877534855512118) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416622745) (lf 7084369473998944649260) (lf 12416622745) (lf 12416622745)) (node (lf 140752589668560) (lf 7231754255613330292744) (lf 140752589668560) (lf 140752589668560)) (node (lf 3309863) (lf 127554489745446) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1107975676206186532) (lf 1543626759)) (node (lf 57728185999399) (lf 9371720687753653223440) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490495621) (lf 9371900862525073948744) (lf 13490495621) (lf 13490495621)) (node (lf 1071986469458493610) (lf 8707754990291166740488) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11610988683) (lf 954846689523949592) (lf 8781695115361749106744) (lf 11610988683)) (node (lf 131404458745999) (lf 9371729699350954491928) (lf 131404458745999) (lf 131404458745999)) (node (lf 114362766885004) (lf 85222083985428) (lf 114362766885004) (lf 114362766885004)) (node (lf 113039213249465437307715638) (lf 107761669537806) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 117110136316053) (lf 900827139401121836) (lf 117110136316053) (lf 117110136316053)) (node (lf 30239992635415) (lf 6420241649148895789096) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164807) (lf 1044936279022436408) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162371) (lf 108861718052886) (lf 3162371) (lf 3162371))) (node (node (lf 86321998758028) (lf 1144021520621748288) (lf 86321998758028) (lf 86321998758028)) (node (lf 1564843) (lf 8265096202707324796972) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 6789068426640514777096) (lf 1990885) (lf 1990885)) (node (lf 3408193) (lf 114362363281476) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548883) (lf 3539285) (lf 15570108504) (lf 548883)) (node (lf 88255274378863047984037892) (lf 1144031961552699459) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12684992669) (lf 9371810776238875213870) (lf 12684992669) (lf 12684992669)) (node (lf 15906709733) (lf 130851011411976) (lf 15906709733) (lf 15906709733))) (node (node (lf 40133852274697) (lf 810737552788455440) (lf 7674737338654227218470) (lf 40133852274697)) (node (lf 128104447385737) (lf 7379562399781945344016) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 1098963530357309448) (lf 40136939708425) (lf 40136939708425)) (node (lf 139654017663150) (lf 1153055654153191432) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 783705509597364358) (lf 878301993364799516) (lf 8707908145663846449220) (lf 783705509597364358)) (node (lf 4362444817) (lf 9371954879332323426328) (lf 4362444817) (lf 4362444817)) (node (lf 6510223433) (lf 12349300792) (lf 6510223433) (lf 6510223433)) (node (lf 17249001657) (lf 1153029266276384782) (lf 17249001657) (lf 17249001657))) (node (node (lf 100615582834835) (lf 900827139535339566) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 7896026211044618059816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287234073) (lf 140750777180230) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195157) (lf 8707745990788493377558) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 17181868148) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 9371630615761105649680) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292335) (lf 7822320306140008218676) (lf 12819292335) (lf 12819292335)) (node (lf 7449927751) (lf 747672310840082440) (lf 7449927751) (lf 7449927751))) (node (node (lf 110510650499205) (lf 1008895936393117712) (lf 140748629147686) (lf 110510650499205)) (node (lf 3020251173) (lf 6420169582758764707864) (lf 3020251173) (lf 3020251173)) (node (lf 57730333745161) (lf 1071941932861472780) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443662515) (lf 129751768203276) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697059469) (lf 1144021518205829148) (lf 1153055658313941062) (lf 114908697059469)) (node (lf 1482805) (lf 6641611578635998052380) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 2097307) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753864851644) (lf 101165002326036) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 48929945346069) (lf 963877534721294388) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639157) (lf 6715398563727063498796) (lf 12416639157) (lf 12416639157)) (node (lf 6241820701) (lf 1108013062084804712) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 114360215797796) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 9076626836764408348708) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 7822176171160722800656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 680003) (lf 9371909859828724056118) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 1153022668803866632) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 810737553325326360) (lf 9076689898154307928120) (lf 9597722763)) (node (lf 1062952877763674252) (lf 6420241640352802766872) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 614411) (lf 1062934733740933134) (lf 614411) (lf 614411)) (node (lf 2007253) (lf 1153049057351761932) (lf 2007253) (lf 2007253))) (node (node (lf 46732801187861) (lf 1008913530189774888) (lf 1099008059235991640) (lf 46732801187861)) (node (lf 134702859460757) (lf 7822284264148849655836) (lf 134702859460757) (lf 134702859460757)) (node (lf 134154714497172) (lf 936839992360697894) (lf 134154714497172) (lf 134154714497172)) (node (lf 1153061708313116862) (lf 8781478922788425629716) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 101165338640532) (lf 900825483422752832) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416524441) (lf 8264961094718503436332) (lf 12416524441) (lf 12416524441)) (node (lf 17181712592) (lf 9076428662987640897544) (lf 17181712592) (lf 17181712592)) (node (lf 3424567) (lf 17181229094) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3441023) (lf 9076843009546522525732) (lf 4765048839)) (node (lf 7046766629) (lf 7379481334988652527632) (lf 7046766629) (lf 7046766629)) (node (lf 1630279) (lf 698134917183275016) (lf 1630279) (lf 1630279)) (node (lf 15906726061) (lf 8560226073697495678984) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293082253) (lf 963877532842246168) (lf 7674737355146901635140) (lf 95118293082253)) (node (lf 1071961176664260750) (lf 7822230218754297856024) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7449747527) (lf 10403102742) (lf 7449747527) (lf 7449747527)) (node (lf 17114783975) (lf 129751902421006) (lf 17114783975) (lf 17114783975))) (node (node (lf 6641530511650192507012) (lf 963864889196724268) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93694038668630720082395158) (lf 7822194198753371848744) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116066455) (lf 891820488761327684) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293443) (lf 17181098006) (lf 3293443) (lf 3293443))) (node (node (lf 19193315342) (lf 963880284506996808) (lf 19193315342) (lf 19193315342)) (node (lf 1400987) (lf 9371954890327439704108) (lf 1400987) (lf 1400987)) (node (lf 1990887) (lf 1153002877594271752) (lf 1990887) (lf 1990887)) (node (lf 3178821) (lf 134153572876356) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 16509747288) (lf 1204357)) (node (lf 95119098552453) (lf 1144037463741677664) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592311) (lf 7896161322331974303790) (lf 4362592311) (lf 4362592311)) (node (lf 16443613413) (lf 6125057697579801018376) (lf 16443613413) (lf 16443613413))) (node (node (lf 79791760533807327459983364) (lf 864780748316999696) (lf 9002902911963730853926) (lf 79791760533807327459983364)) (node (lf 1044928033423917192) (lf 9371810759746200797200) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745223) (lf 698139315498287116) (lf 57730333745223) (lf 57730333745223)) (node (lf 909421) (lf 7305550241306580729868) (lf 909421) (lf 909421))) (node (node (lf 1187857) (lf 900827138327379996) (lf 1153055658179723332) (lf 1187857)) (node (lf 532521) (lf 7379454319987958022172) (lf 532521) (lf 532521)) (node (lf 14027399313) (lf 13288824902) (lf 14027399313) (lf 14027399313)) (node (lf 16443580601) (lf 9076689875064563744782) (lf 16443580601) (lf 16443580601))) (node (node (lf 118209782161559) (lf 1008913530592428078) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813337) (lf 7896071247040891846696) (lf 31339772813337) (lf 31339772813337)) (node (lf 761939) (lf 1071971070926241872) (lf 761939) (lf 761939)) (node (lf 3326231) (lf 1153030366324899862) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 747687704002871332) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 6641530507245635469328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581121) (lf 8265096207105371308084) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 9002758780282980319240) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187435657) (lf 1143993478645571600) (lf 9003083055948826001446) (lf 110511187435657)) (node (lf 4094009381) (lf 7379400274593406222360) (lf 4094009381) (lf 4094009381)) (node (lf 128107132035271) (lf 698139315632504846) (lf 128107132035271) (lf 128107132035271)) (node (lf 1675403390463279188) (lf 1153011673955860492) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 936828446616682632) (lf 878297596123529256) (lf 1098992666073038928) (lf 936828446616682632)) (node (lf 64325255864357) (lf 9371729701549977747484) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610133) (lf 882795697320525860) (lf 64327403610133) (lf 64327403610133)) (node (lf 2089087) (lf 127553281785876) (lf 2089087) (lf 2089087))) (node (node (lf 31337759285257) (lf 1144013272338382900) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107875993) (lf 7895990184446622285868) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843297) (lf 1108016360619688046) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 130852890460196) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3211639) (lf 1153029267752779812) (lf 13221666949)) (node (lf 2751782949) (lf 6420241635954756255760) (lf 2751782949) (lf 2751782949)) (node (lf 1728707) (lf 9371846814931498893376) (lf 1728707) (lf 1728707)) (node (lf 15638257833) (lf 8560172030501967134728) (lf 15638257833) (lf 15638257833))) (node (node (lf 24740152582149) (lf 878301993096364056) (lf 9002947957855609290808) (lf 24740152582149)) (node (lf 7449468967) (lf 7822194189957278826520) (lf 7449468967) (lf 7449468967)) (node (lf 15906513099) (lf 698140415546802196) (lf 15906513099) (lf 15906513099)) (node (lf 16443547861) (lf 7305586271203111387150) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108257235091) (lf 878297596391964716) (lf 140753863868504) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 7822320292945868685340) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254343) (lf 1071947981182058534) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249067201) (lf 1153035863748902932) (lf 17249067201) (lf 17249067201))) (node (node (lf 1286299) (lf 954870336271843392) (lf 1286299) (lf 1286299)) (node (lf 1007677) (lf 7896071249239915102252) (lf 1007677) (lf 1007677)) (node (lf 827427) (lf 6124958618387998687240) (lf 827427) (lf 827427)) (node (lf 3277113) (lf 12348751928) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355786375) (lf 139651063988259) (lf 7674674288259443916838) (lf 13355786375)) (node (lf 3825541129) (lf 9371729694952907980816) (lf 3825541129) (lf 3825541129)) (node (lf 118210990497927) (lf 10402988040) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941677) (lf 1062924286098604040) (lf 1941677) (lf 1941677))) (node (node (lf 10537246853) (lf 1144021517937393688) (lf 8781541999571487998020) (lf 10537246853)) (node (lf 4362461229) (lf 8264961083723387158552) (lf 4362461229) (lf 4362461229)) (node (lf 7449665551) (lf 882790749182656534) (lf 7449665551) (lf 7449665551)) (node (lf 16577781943) (lf 17181032462) (lf 16577781943) (lf 16577781943))) (node (node (lf 7822230220957683957892) (lf 1008900880973979692) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091751) (lf 6641611585233067819048) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108003719927611542) (lf 1062957274601717828) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3482023) (lf 9076536757075279380502) (lf 3482023) (lf 3482023))) (node (node (lf 303139) (lf 963886879429279828) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 7896017207143898185774) (lf 4362575917) (lf 4362575917)) (node (lf 1925283) (lf 8559964864919107715080) (lf 1925283) (lf 1925283)) (node (lf 3293509) (lf 13288276038) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3211609) (lf 17181769832) (lf 1204359)) (node (lf 99517413499013) (lf 6420151563962208682000) (lf 99517413499013) (lf 99517413499013)) (node (lf 516151) (lf 7084369478396991160372) (lf 516151) (lf 516151)) (node (lf 16443547813) (lf 8560027915313891016712) (lf 16443547813) (lf 16443547813))) (node (node (lf 79791760605869320014209028) (lf 900799095143686160) (lf 8560226090190170095654) (lf 79791760605869320014209028)) (node (lf 1400875) (lf 9371846788543219826704) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 747682759690207244) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726417) (lf 1153003977374351372) (lf 7315726417) (lf 7315726417))) (node (node (lf 1140973577) (lf 963859940924637212) (lf 1153035867104346182) (lf 1140973577)) (node (lf 3691421747) (lf 6420241642551826022428) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1007704) (lf 1728595) (lf 1728595)) (node (lf 135256306679992) (lf 1062927584633487374) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 963853893275631750) (lf 819754099167117364) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 35737953542185) (lf 7896107275837910876200) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827019) (lf 127553751547992) (lf 1827019) (lf 1827019)) (node (lf 3375389) (lf 1062931982679998486) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 9002758795676143108132) (lf 4630618117)) (node (lf 127005338443943) (lf 7822122127965194256400) (lf 127005338443943) (lf 127005338443943)) (node (lf 1153027620231151800) (lf 7822284278442500816950) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257831) (lf 7305739390291907379208) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379382255801213173892) (lf 878287699444989976) (lf 7305793459875714990136) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 6346436649659320827928) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 738675560569667598) (lf 114912455598217) (lf 114912455598217)) (node (lf 13724904574675183108148) (lf 7305739392490930634764) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1543675923) (lf 900812295390167080) (lf 8781695128555888640080) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 7896017197248293535772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 1062939682415673380) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14093884496544902529086) (lf 17181081620) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10330428896601853558792) (lf 900819985864613942) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288703129) (lf 7822230229749414133804) (lf 106115288703129) (lf 106115288703129)) (node (lf 193520556802136) (lf 140753998405750) (lf 193520556802136) (lf 193520556802136)) (node (lf 3162407) (lf 101166210285606) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3342711) (lf 1044925280483475492) (lf 1006706695)) (node (lf 3825541159) (lf 7379472327789397770256) (lf 3825541159) (lf 3825541159)) (node (lf 97926681115941660810297348) (lf 8265105220901695832128) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1049465172316979368) (lf 1153029265873731592) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95117487743115) (lf 900809545872900120) (lf 1098979471933505592) (lf 95117487743115)) (node (lf 131403384971431) (lf 7084333434206809341976) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027366541) (lf 828747553519894548) (lf 14027366541) (lf 14027366541)) (node (lf 69826975031351) (lf 1153003977508569102) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516339658901) (lf 864785697394393132) (lf 1153055660595642472) (lf 99516339658901)) (node (lf 1499191) (lf 7896161312436369653788) (lf 1499191) (lf 1499191)) (node (lf 12618104419557713788998) (lf 882806692436803640) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2105569) (lf 8707908119275567382548) (lf 2105569) (lf 2105569))) (node (node (lf 1279055281468375052) (lf 1008911876090257472) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1548467) (lf 7896107278036934131756) (lf 1548467) (lf 1548467)) (node (lf 942147) (lf 8559928836122088685576) (lf 942147) (lf 942147)) (node (lf 3506491) (lf 134152767569976) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 734172510832263184) (lf 8781478932684030279718) (lf 11208417415)) (node (lf 101716168335525) (lf 8264952072126085890064) (lf 101716168335525) (lf 101716168335525)) (node (lf 963880284776317062) (lf 828747552714588168) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8523735087) (lf 140746615881736) (lf 8523735087) (lf 8523735087))) (node (node (lf 1171471) (lf 774704902311346204) (lf 936856480538820676) (lf 1171471)) (node (lf 3154452497) (lf 7896071238244798824472) (lf 3154452497) (lf 3154452497)) (node (lf 1504262754050555918) (lf 1044920335768289302) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 140204310323415) (lf 8781388847497343172622) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3691192343) (lf 1144021519279570988) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669463) (lf 7895990182247599030312) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 140750642962500) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260681) (lf 8560036930209727168534) (lf 3260681) (lf 3260681))) (node (node (lf 1351843) (lf 1008922871206674499) (lf 1351843) (lf 1351843)) (node (lf 4094009373) (lf 7379517380278345973806) (lf 4094009373) (lf 4094009373)) (node (lf 7852597349) (lf 91268592222216) (lf 7852597349) (lf 7852597349)) (node (lf 3260743) (lf 134153707094086) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90119) (lf 3375445) (lf 130855843250256) (lf 90119)) (node (lf 29140078370853) (lf 1008923970718318659) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058221) (lf 7822284274044454305838) (lf 12685058221) (lf 12685058221)) (node (lf 7852564549) (lf 9127526408) (lf 7852564549) (lf 7852564549))) (node (node (lf 40133852209159) (lf 878296495001272336) (lf 8707745999584586399782) (lf 40133852209159)) (node (lf 128104447402121) (lf 7896026197850478526480) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453701) (lf 1044920334828765192) (lf 44535120453701) (lf 44535120453701)) (node (lf 139654017663206) (lf 9003074032256896827400) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 96216999387271) (lf 810733699330375708) (lf 1071964470836396100) (lf 96216999387271)) (node (lf 4362444841) (lf 7896161310237346398232) (lf 4362444841) (lf 4362444841)) (node (lf 794705) (lf 11007123492) (lf 794705) (lf 794705)) (node (lf 16577896681) (lf 7674728318260832927758) (lf 16577896681) (lf 16577896681))) (node (node (lf 47832446984211) (lf 900815587817930787) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651925142) (lf 7379508369780556333096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 1071965573368102982) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195149) (lf 8781478923887937257494) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3391835) (lf 135255903092846) (lf 1597579)) (node (lf 8412526037914533249156) (lf 7822104113566684741648) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575607) (lf 7896071253637961613364) (lf 12953575607) (lf 12953575607)) (node (lf 7986815079) (lf 7231871349203642138632) (lf 7986815079) (lf 7986815079))) (node (node (lf 110511187370119) (lf 963859940119330832) (lf 1071947978161979430) (lf 110511187370119)) (node (lf 11745452171) (lf 9371954874934276915216) (lf 11745452171) (lf 11745452171)) (node (lf 57730333810761) (lf 85221547114508) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986913395) (lf 114358605185036) (lf 7986913395) (lf 7986913395))) (node (node (lf 5435957261) (lf 1008913529384468508) (lf 9076843028238220197958) (lf 5435957261)) (node (lf 16308953267) (lf 7822194192156302082076) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 16375570548) (lf 16309215443) (lf 16309215443)) (node (lf 17248985277) (lf 1153003977911222292) (lf 17248985277) (lf 17248985277))) (node (node (lf 1253401) (lf 954862087988478004) (lf 1253401) (lf 1253401)) (node (lf 106115288719541) (lf 9371900844932887904296) (lf 106115288719541) (lf 106115288719541)) (node (lf 122059885199514) (lf 1062977065811017832) (lf 122059885199514) (lf 122059885199514)) (node (lf 3408159) (lf 91270471270436) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 8560118002699601379364) (lf 10000343173)) (node (lf 127005875364007) (lf 6420223621556246741008) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 8265042165009354391606) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 8781478916191355863048) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 878296495538143256) (lf 8707755016679445807160) (lf 1138699)) (node (lf 846771849111306380) (lf 7822176175558769311768) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044945627757707400) (lf 936833944174329870) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443662549) (lf 1062926485121859596) (lf 16443662549) (lf 16443662549))) (node (node (lf 29139004497941) (lf 963862690173468712) (lf 1071984262045827160) (lf 29139004497941)) (node (lf 134702591025317) (lf 7896026204447548293148) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 828753601303609382) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153061708850118878) (lf 9076545763175022510100) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 101715094462601) (lf 1008906378532118582) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288604825) (lf 7379517379178834346028) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101313232) (lf 7305541231908302716936) (lf 15101313232) (lf 15101313232)) (node (lf 3326247) (lf 130853024677926) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617368583) (lf 3359103) (lf 140748494929956) (lf 2617368583)) (node (lf 57727112241161) (lf 6641611572038928285712) (lf 57727112241161) (lf 57727112241161)) (node (lf 15369674949) (lf 9371909869724328706120) (lf 15369674949) (lf 15369674949)) (node (lf 1941613) (lf 8781541966586139164680) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720901) (lf 954870333587488792) (lf 9003083065844430651448) (lf 86321394720901)) (node (lf 855780147877691534) (lf 6715425574329711493144) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 129756332376204) (lf 1044920335634071572) (lf 129756332376204) (lf 129756332376204)) (node (lf 17114783987) (lf 108861181181966) (lf 17114783987) (lf 17114783987))) (node (node (lf 99516339626117) (lf 954857689941966892) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633258007) (lf 6641602578033813061672) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 1071957876786708536) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 10067050518) (lf 3195139) (lf 3195139))) (node (node (lf 103364630364308) (lf 954873085252239432) (lf 103364630364308) (lf 103364630364308)) (node (lf 1564827) (lf 9371900847131911159852) (lf 1564827) (lf 1564827)) (node (lf 1876163) (lf 8559955857719852957704) (lf 1876163) (lf 1876163)) (node (lf 3506497) (lf 13154058308) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 15838576728) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 1144031966183538774) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548461) (lf 7822320302841473335342) (lf 1548461) (lf 1548461)) (node (lf 16443580645) (lf 134149546344456) (lf 16443580645) (lf 16443580645))) (node (node (lf 40134926016521) (lf 810727102260609040) (lf 891803991590617126) (lf 40134926016521)) (node (lf 128105521160329) (lf 7822284257551779889168) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852103) (lf 1107970729612066824) (lf 48933703852103) (lf 48933703852103)) (node (lf 139654017630382) (lf 1153056753664835592) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 95667176464522) (lf 864780749122306076) (lf 1153049061109858372) (lf 95667176464522)) (node (lf 532525) (lf 6346436651858344083484) (lf 532525) (lf 532525)) (node (lf 5436416017) (lf 12349038648) (lf 5436416017) (lf 5436416017)) (node (lf 16577798329) (lf 7674737325460087685134) (lf 16577798329) (lf 16577798329))) (node (node (lf 118207768879251) (lf 954858784151855150) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 8264961092519480180776) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438565912) (lf 114359611883600) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3277077) (lf 1153029266813255702) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3318163) (lf 17181884534) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 6198808649475800924176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17114325175) (lf 7896107282434980642868) (lf 17114325175) (lf 17114325175)) (node (lf 7449927719) (lf 8560036922513145774088) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370117) (lf 1008885487811190800) (lf 8707908129171172032550) (lf 110511187370117)) (node (lf 3020251149) (lf 6641530511643681980440) (lf 3020251149) (lf 3020251149)) (node (lf 114912455614661) (lf 1098963530625744908) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577880275) (lf 134149814779916) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697059465) (lf 774711505823563816) (lf 1153056757825585222) (lf 114908697059465)) (node (lf 31339638579237) (lf 6715398554930970476572) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 2097275) (lf 1744981) (lf 1744981)) (node (lf 17181868220) (lf 107762072190996) (lf 17181868220) (lf 17181868220))) (node (node (lf 31337759301641) (lf 1008905283517022260) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719529) (lf 7084333445201925619756) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101321431) (lf 140753058881640) (lf 15101321431) (lf 15101321431)) (node (lf 3522847) (lf 11006574628) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074117765) (lf 3195253) (lf 7305793448880598712356) (lf 11074117765)) (node (lf 8486322021408760414342) (lf 7895963147455695224848) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1614019) (lf 7822320312737077985344) (lf 1614019) (lf 1614019)) (node (lf 7047028777) (lf 7305793433487435923464) (lf 7047028777) (lf 7047028777))) (node (node (lf 13624270987) (lf 878300893584719896) (lf 936849883469054008) (lf 13624270987)) (node (lf 1062952877763625100) (lf 6641602569237720039448) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925323) (lf 1071941932995690510) (lf 1925323) (lf 1925323)) (node (lf 2007221) (lf 1153051256375050252) (lf 2007221) (lf 2007221))) (node (node (lf 83418980840614172431630340) (lf 1144006672785104936) (lf 140753326932056) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 7896071240443822080028) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098995421161226388) (lf 91269867700262) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1148553160883421374) (lf 9076626827968315326484) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 828746454143238280) (lf 900827140743299136) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7084382990303170461848) (lf 9371765739143089799212) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 843877) (lf 1152998479547695112) (lf 843877) (lf 843877)) (node (lf 3506487) (lf 107764488110136) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597689991) (lf 3473791) (lf 1153049058962374692) (lf 9597689991)) (node (lf 31338833158153) (lf 7822203192758487072784) (lf 31338833158153) (lf 31338833158153)) (node (lf 5839069255) (lf 698136016694919176) (lf 5839069255) (lf 5839069255)) (node (lf 1941733) (lf 8707800026287440527368) (lf 1941733) (lf 1941733))) (node (node (lf 10537279629) (lf 1008889885857701912) (lf 891820484265033796) (lf 10537279629)) (node (lf 1071961176664227982) (lf 9371756720948718764056) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436399631) (lf 10067337238) (lf 5436399631) (lf 5436399631)) (node (lf 17114783959) (lf 130851414065166) (lf 17114783959) (lf 17114783959))) (node (node (lf 7822122132367603810436) (lf 963864884029186092) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123407855638) (lf 7895981175048344272936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 936856485035114564) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3318163) (lf 7305649325995941199894) (lf 3318163) (lf 3318163))) (node (node (lf 19193643030) (lf 1008916280780783688) (lf 19193643030) (lf 19193643030)) (node (lf 855787295240175770) (lf 6715425586424339398702) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1892547) (lf 82472499068936) (lf 1892547) (lf 1892547)) (node (lf 3195205) (lf 135253084520516) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 2097240) (lf 1335429)) (node (lf 125905692598437) (lf 5756068777307456864272) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592303) (lf 9371900848231422787630) (lf 4362592303) (lf 4362592303)) (node (lf 15906676933) (lf 6789140484234552836104) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605864921497911300) (lf 864770297789153296) (lf 9076689888258703278118) (lf 79791760605864921497911300)) (node (lf 8560118005452542083208) (lf 7822320286348798918672) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166964745) (lf 698140415009931276) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944145) (lf 639588118806249484) (lf 7449944145) (lf 7449944145))) (node (node (lf 9346855575561) (lf 954852741669879836) (lf 936857580050448454) (lf 9346855575561)) (node (lf 335889) (lf 7822176177757792567324) (lf 335889) (lf 335889)) (node (lf 15101206673) (lf 13288562758) (lf 15101206673) (lf 15101206673)) (node (lf 17248886969) (lf 936826793724870670) (lf 17248886969) (lf 17248886969))) (node (node (lf 118209782145171) (lf 1144009971319816227) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558569) (lf 8265006128515753967656) (lf 35737953558569) (lf 35737953558569)) (node (lf 761931) (lf 1098992668690514000) (lf 761931) (lf 761931)) (node (lf 3408153) (lf 936831191771381782) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 8560036937906308562980) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 6715317483540607893520) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 9371900851529957670964) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040927463) (lf 9076545756577952743432) (lf 16040927463) (lf 16040927463))) (node (node (lf 110512261177481) (lf 1144021517400522768) (lf 9076870032243798425638) (lf 110512261177481)) (node (lf 3020201997) (lf 7822122132363240767512) (lf 3020201997) (lf 3020201997)) (node (lf 114912455614601) (lf 698140415144149006) (lf 114912455614601) (lf 114912455614601)) (node (lf 1675403390463279156) (lf 7305658327697637818380) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 114358941237388) (lf 819747494782369827) (lf 1107999865461997648) (lf 114358941237388)) (node (lf 64325255864341) (lf 7084360458003596869660) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 891802896575283236) (lf 64327135043605) (lf 64327135043605)) (node (lf 1720444884832141422) (lf 130851816718356) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 48929945329673) (lf 1144013269854871604) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639145) (lf 8264925065921484406828) (lf 12416639145) (lf 12416639145)) (node (lf 53332555800657) (lf 140753461534830) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260709) (lf 134151425392676) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 891802892078989348) (lf 13221798021)) (node (lf 31338833174565) (lf 6641602564839673528336) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 7896161332227578953792) (lf 1613893) (lf 1613893)) (node (lf 15638241481) (lf 8707745983091911983112) (lf 15638241481) (lf 15638241481))) (node (node (lf 24740957921293) (lf 864780748853870616) (lf 9076734934150581715000) (lf 24740957921293)) (node (lf 7449468943) (lf 8264916047727113371672) (lf 7449468943) (lf 7449468943)) (node (lf 14027415693) (lf 10403086356) (lf 14027415693) (lf 14027415693)) (node (lf 16443547829) (lf 7674521152677973508110) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339626131) (lf 810742501865848876) (lf 140753998102616) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 7896107269240841109532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1098969578946330662) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249067233) (lf 1062930883168370708) (lf 17249067233) (lf 17249067233))) (node (node (lf 1269907) (lf 963875884313002048) (lf 1269907) (lf 1269907)) (node (lf 1007679) (lf 8265006130714777223212) (lf 1007679) (lf 1007679)) (node (lf 942183) (lf 7231763262812585050120) (lf 942183) (lf 942183)) (node (lf 3359035) (lf 127555697705016) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134610055) (lf 734170311808974864) (lf 828753596807315494) (lf 10134610055)) (node (lf 7046897705) (lf 7084360451406527102992) (lf 7046897705) (lf 7046897705)) (node (lf 127007083520135) (lf 9127813128) (lf 127007083520135) (lf 127007083520135)) (node (lf 1957999) (lf 1071931485487562760) (lf 1957999) (lf 1957999))) (node (node (lf 11610988677) (lf 756694358065217564) (lf 9002902928456405270596) (lf 11610988677)) (node (lf 3154485265) (lf 9371765728147973521432) (lf 3154485265) (lf 3154485265)) (node (lf 1504262754050588742) (lf 891797948437413910) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16577650871) (lf 6125057700878335901710) (lf 16577650871) (lf 16577650871))) (node (node (lf 7822230220957885309060) (lf 1008913530458210348) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015777091735) (lf 7084333443002902364200) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553853078) (lf 1071964473856475204) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3547567) (lf 7305658333195195957270) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 963886874261880899) (lf 319523) (lf 319523)) (node (lf 4362575901) (lf 8264952088618760306734) (lf 4362575901) (lf 4362575901)) (node (lf 1990851) (lf 8707538817509052563464) (lf 1990851) (lf 1990851)) (node (lf 3342661) (lf 127556637229126) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335431) (lf 3277145) (lf 130857722298476) (lf 1335431)) (node (lf 125906229502117) (lf 6641512492847125954576) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341879) (lf 7379517383576880857140) (lf 8523341879) (lf 8523341879)) (node (lf 15369543845) (lf 8707601867903835865096) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122371432583) (lf 900827137522073616) (lf 9076734924254977064998) (lf 84122371432583)) (node (lf 3154485291) (lf 8265096187314162008080) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 828747552983023628) (lf 44535120437257) (lf 44535120437257)) (node (lf 893033) (lf 90169349013516) (lf 893033) (lf 893033))) (node (node (lf 44531361898505) (lf 963856087936163868) (lf 1044943972181147718) (lf 44531361898505)) (node (lf 12282405043) (lf 6641602571436743295004) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 15570526312) (lf 5839167571) (lf 5839167571)) (node (lf 140753999036600) (lf 1071934784022446094) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 963870386017198226) (lf 864790095440904244) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 35737953542169) (lf 8265042157312772997160) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 130852286480472) (lf 1826971) (lf 1826971)) (node (lf 3391773) (lf 1071939182068957206) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 9076545771971115532324) (lf 2483200005)) (node (lf 100616656707719) (lf 7895909104260166680592) (lf 100616656707719) (lf 100616656707719)) (node (lf 140750441922748) (lf 7896071254737473241142) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577847527) (lf 7674674271766769500168) (lf 16577847527) (lf 16577847527))) (node (node (lf 7379454313395251101828) (lf 756688304778575896) (lf 882806687940509752) (lf 7379454313395251101828)) (node (lf 130303739125925) (lf 6641584554839210524696) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 747682759824424974) (lf 128106595131529) (lf 128106595131529)) (node (lf 1675403389523623988) (lf 7674674273965792755724) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 10134659219) (lf 900827139132686376) (lf 1153049061915164752) (lf 10134659219)) (node (lf 101716973740197) (lf 8264952078723155656732) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974708232082422267924) (lf 1071946881670430756) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141304358953199) (lf 6125057704176870785044) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10330573028832560988180) (lf 900827140072210486) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953526453) (lf 7896017206044386557996) (lf 12953526453) (lf 12953526453)) (node (lf 193520556802128) (lf 76974940848136) (lf 193520556802128) (lf 193520556802128)) (node (lf 3211559) (lf 107763280150566) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1062939679261392932) (lf 1543577607)) (node (lf 2751782921) (lf 7822194185559232315408) (lf 2751782921) (lf 2751782921)) (node (lf 11953940565910645915652) (lf 9371909865326282195008) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 7674737322161552801800) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731940491) (lf 900803493190197272) (lf 1107986671322464312) (lf 9731940491)) (node (lf 105015105872015) (lf 7379481339386699038744) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906513037) (lf 882790749048438804) (lf 15906513037) (lf 15906513037)) (node (lf 13798732086116386390102) (lf 90169483231246) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 117108525703317) (lf 864785690951942188) (lf 1153056760107286632) (lf 117108525703317)) (node (lf 31339772698647) (lf 8265096193911231774748) (lf 31339772698647) (lf 31339772698647)) (node (lf 12617969311018801217558) (lf 891813891691561016) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2105537) (lf 9076870022348193775636) (lf 2105537) (lf 2105537))) (node (node (lf 1279072875734867988) (lf 1008913531800387648) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1548459) (lf 8265042159511796252716) (lf 1548459) (lf 1548459)) (node (lf 106994141370981130044981282) (lf 1152999579059339272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522875) (lf 135252279214136) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355901063) (lf 878287698908119056) (lf 9002839861568947552294) (lf 13355901063)) (node (lf 92919941079177) (lf 9371756716550672252944) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035937878814244998) (lf 882790748243132424) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909359) (lf 8707908112678497615880) (lf 909359) (lf 909359))) (node (node (lf 3154255887) (lf 783715955829489692) (lf 8560226106682844512324) (lf 3154255887)) (node (lf 385065) (lf 8265006119719660945432) (lf 385065) (lf 385065)) (node (lf 1712209) (lf 1071941933532561430) (lf 1712209) (lf 1712209)) (node (lf 140204310192311) (lf 747675609374965774) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5838675991) (lf 810743601377476654) (lf 5838675991) (lf 5838675991)) (node (lf 100617327796375) (lf 8264925063722461151272) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603545) (lf 936857584546742342) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293449) (lf 8781397859094644441110) (lf 3293449) (lf 3293449))) (node (node (lf 1368227) (lf 1008922877850550356) (lf 1368227) (lf 1368227)) (node (lf 12953559221) (lf 7896026214343152943150) (lf 12953559221) (lf 12953559221)) (node (lf 7047258181) (lf 101164197019656) (lf 7047258181) (lf 7047258181)) (node (lf 3293511) (lf 135253218738246) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p31775 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdac95892c9257b4af43ff45658aca169a96dc65f0d0e4b6637385faa5af018c9615273896219723fac7e110b91dbe0ff824e813b1dbc3fa40038006062a04dc63324e5000604d800101394b561bd824ea5a7197c34552d18f3e1e9a92cd2590fdd4b3e0f18174a59b00dc92952cb83ee18cc1b58234a59307dc31a8234a42b18f490a526183ee06bc1af926101354b1e1698232a58b0b4408952c3889218c42aa8470a58301540e752bf908a194295ec82f0f894aee2ce84e2a5730b541195253888e181c298845c8aef114425992528aeb15d42cd8576a3cf02048f352b78a4215ca95ac6a90c3617ea959c53308b9464e2279192a55b0dac95652b18c62156c23852afa52a018c422877f81320e2e417877e87130e241f1838aa47707d491d52ad83ee4a9a955c0150022066a954c1f704c608cc92f8098a54f18ac034823488f7114423d52a58f861e4e423879286b701ec23f435786b60f741ab52a3a2f607ba950c5af0b8d205e0408816907b057c2a645df8bbe1b7c41e886310a9068e217874a833f068c00e819ea53f1bc4908529d83fa013c110529b87420e4c1ce8af0a5334a647998fd503563d9a94cd2991e5a06cc7925299837206b47b15297827e05b294ac6290ca14a4e30f82288a87150c2d35291819a03ea947c42d07054a362fc802ca51704fc0ce420d83ea00ec15e820ca51304fc0b952878ec61732942c42923c14a0e1e480c4a50321cc3efc3d90fd61f7a93fc86d0f9b217c3e641e983aa07a293ec3c9087149ee29186b0909f218c4275279819a042a93bc73f0d0d49d610082a3005949ce1b08234a4e310a421c526f85a21a2a936c01f0bf549ae224806d08e11af635e92698f6e21464238850a4cf0c7c1f7526587c20fb4163526383fe190c2fd5261846a497e3478778a4bb0a0c32180730499373609381291b99496e04b87b38f664966431877aa4af1a3c41f5255812e1fe63fc88610ef1202e42f880aa4a7012c2355251906616f222dc44708b5493e3d8924d90c21fe2925d24b1f8a09547d8524b84da09847d352498b4a1392923c00701b149160fa820ca4870b9c3455241888e17fc24e845aa47f1e243da523d8d160a841f7523b8666180401f820ea47317fc25086508f7b0e943de88610fa148de91b812702323ba291bce9302423a9a91ac6d90e5d48ce09f816ea4631184272522f8b661bfc3a5522d883a05f40f7522b8842040c0f852298daa1b1c2fd5227906e20e43f352238b62488a912c6cd0e65488e3ad922188561d32221c7730f5105de39787310d5218542fd417182e200540bb444183fa012430e83470512089a062c44307b61102061c0c50022030a3b4c023003a042a3b3c00f0ed21d9a241c07f0905487e373874b0b361ac239dc5bf0e7648768bc8830a43720d43ccc85f0f3147ce005800123e5120e228856d0c8a120a90cc4310e9d485e30982810cb948560ff8379050a093a909c601041948462178748a41f18f4127520d864e0fba905c6d30e39482622884b50c761202903c31f0709207e8fd87d28ed71dac40f85908fab211c3ea5205889e07f402b802ca38314842d34853896247d2004c009000247023c6c8630f191dbe3b78852a407333c2d35201a3f621028ffc82f0fe947060a791c10b2147f640e91fb90c61eca8fcc391157d47de25a91f58c7647ba3ddc053069e05ca3b8c7710f7503460ec80d0a3e716448e1845ca3e3211c40f447d88a211f28f7c45108fd477e0ff91dea3cf11448f347778f5e16fc3bb883aa3bf093c31e8649098d1e968ef87a4a3db19dc17651eb89f2462e3ba87aa900b462c40251e98cbe1a1a8f3c64908fd09460ff8250a3cb04fc0cd51e38a26171a8f0c2a105d9200e40191df90d220c28eec16902b200b28edc15502c600b28ecc4510905475e2288649090547560ff864904a1474e28984e490af1fc43c4c8570f114746202843ea39707548e551cf90d2200a3c7c8470f1d47068e0878ca39b218c3f748178c92093a407c869101d204e3cf88328eeb1dd440247738ee6204a3e7c81710721f3a8dcc1d52371472e20181e8a3931fd441787b8a38f10048d651c58b22470e3f791c190c620728dfc7cb10be1e828dec7ef10c621028ddc1d9021546e620881e8a36f18fc34351b585420ba28d9c2071f51219e2f085e30d0d212643388691091212e3ba884a8e6f1c8433d8736a2eb0ef48ba51b1871a0fa417851af8402080c1f751718e42106c33d9171086d46b615082cca2e345c439d51ab881e19d439951a980de02fc009810aa34f01dc08551a58fca1e7e432879ea347101c16347c990ca1f228d0c45308aa169a8cfc89f113600b22b0c51f0ac1467618f82a1080e0fba8cdc30f063229728ccc40902ba45aa8cbc1e903ca10240b9519582ca074a8c9c61b08d546463d8868f90c21ef2346c68d0bd61a3a8c7c67f1ddd0446080917c821f043c00d81108fd31ddc3f4518d8e421cea8c5c84d10dd462609f802ca30f14842a6518580de042a8bec72122f9460e0f891818fc645fe43487a4a2fb19ec212873b03e245ee43887ad90721eb28bcc86910cd45de1dd917587fe10e28b9c407059145c643388690fc545be0ea80f9081a07a28b6c5070b7d079e0ea815f03cd45ae0ea81e6a2d316ac1fb81dea2cf10640f751658172074a8b1c4cf09c5) (ReplayFast.packedGroup 6 0xd6a9d5c07d27054ea6324824ca70f1fe404a434386864e1a9d3c07301814aa6037812b019a4aa29d2c03b056e49129d1c0410666083a9d0c06906be4c729cfc80b10494e7630e8226a6f34de4420539b863e10b41c35399880e46b29cbc165230d4e560c78142a72701c40e380c0a7230a34024807327054e3e2cd85c6a71b010c305938906664e2e3fb8771041d4e26299845ca70b09b42509384a70f0b0411047c78f8e11c29c2c60b248a472422e53838c7a184c8cec76f049a089c8ce8224a703187c1134a99953205fc512537f8c3e08929bec1ad26f74c5c2ab876b8ed61ff29bcd1fb041d4dde03a84b9017d4dd603a92f28f1f1e3c3db5373809612fc05f4b8d871e0e241af8b8ca6e310248b5532d80861174107852f26594b7e3158267046511660208458a55318d4036868f25be08ca128c2e30c8609427bac2e325513dc67b885571ee94c5e0359316a6df1b042fd536d8d4e494c37188270fe54dae2de87d910654da618f8350a4f70c9c93d535b855217ea9a2c5590dc541663518fac9edf41647b753158c6e4b4a42bc603019200f415d80d910ae116a34bcedf26b61a5a22cc53308b11a5e9a2869709723eaa34bc6971dbd3bf63cf91688d2f4c5403a8fad26d23bec34b93651df94da603a8fad09e247643208fb4a6cf0d242a453658c8247629b1c14107194d8641f9294906f197c41b535fa39a210491c535d8bfa1942920c03d24814d6e2778faca6b3181c22e535782fe05f46225355830211c29a9cac502fe2e729a8c2d304654d3e1ed838ca69b100c8b55345a68a3b7a7bac55b20c93dc67b885551ee94d2e1438073017d4d260ff86430ede00b41928142a55f4abc823826120614d1e2ce85c6a0b3155c2ac9058a68b4d0c98ad3151f59151e2a39192a68701d423e534180ea483a99fc2870c7a197299ec4d101a14cee69b85a6a36310b48d853398c1a197299bc071033949869308faca66b019c169862b046541ae351869b20d54cc695e92c8a62b13bc7d5530f885a0e1297bc6370cba1d5c43352ed81b600b2973c76301894b7631b91e8a58f13bc2768efca56b16c43ab85caa563166c2a647c790021f1c11952af84ee097481b52a98c860932930d26120ae121c82852618936123c82752138c921202907c63b0901465e0d692e6904706b4411486980c24aa2432c499255d218e131926090c307548cb485f80da4bb242cc495261d213602e9314908f0d84907483980c24b1a2eac0690ba920de22792b4905f01b496e482d88924ac2415c06d25ed20a60fa9212841707d4105421183ea0842104c1f50411083e0fa820e88b3111c22c445f888e117a11bc1f7046d08be0fb822e88e31124238423383ee08ca118c1f704611cf6390873c8e731c8439c47eb89424cc23d7c7eb0f5d1e8e3f587a28f371fac3cd47db90721f6a3f0c839106d1e063f087808edb20bc3b647ff905e1ffa3c5c82f0f15032e42680ca8f97217c3e547d990ca1f623b2c8650ec91f7643487dc904f211c42c478790c61e1a007c861001d16664168598904b20a42cc47dd904a16623edc82b0b311f66413859887b31f741ec47838fb60f623b2c7d907b1032e3c180ca801f1d94007476d8eda003a999c64108f54b2603692c8a5af125c96b435b88a20d6a949c1fd25250836302820ca47709c491d52178c7a485a0a1c1d7028509360ff824c849707fc12541e583aa07920f5c1d503d508a60fe8228844f07f4113422383fa088a112c1fd044909260ff824889031144240432b84060caa296c4550a5908860fe8220a6071914981521580fa4852917c42f245d475604091d48feb0fa41f28384859f12843fa42358c5607dc92b823485970b2c1ef82cea61305140e652a7896647ba8e1d2532386164a952c06903ee4c2495292a6a5671284959533180824aca997c07524bb19048f7519d885a4672127c28300e607fc92e864305ba0b84127532d865a05ca995c07305064b523e3c7e10f8d4ca626884e6849f093c1b9c37307dd4c9e011810ca37b16cc90c47f5808248e48de92b28f2b1fd43ca5257a4ae1942992c1ff06f6191c12552d583fe4b52991c833101321944045321865a053a959c4470bfe4aca98bc449262d4c7e04091d688bb111c22e531d83ee08d298dc117012d205e0ff8816a63300cc0db8098a62f155c23852b983ee4ae240bc379102d4c5631592c6a62701ec8ec53118246025a987c5fd25294b5632392d4a4ef197c93b530da4b20262985c6110cb94c2609e81ad03154be60e492f8a60f497c04945658ad21592982c63b090a47ba981c45100fe15b424053018c7611fe228807508fd483e13180610c66483a97fc6370cb94bf630385370d754bee0118112a5f3011c06047d790d21f5c1ec52c783ee097c96352ed8aae1124131863525da4bde1af92c88fdf111c0dc87eea5eb196c05e52f388a218ec25c847ea5e307fc40b520f81361a9c42dc6e30fea1f1a410c1c3018120760ff920e8fdf14cc0208591103a2084431882f0fde216c22e85d10dc5208e09e8533031616443ca87e110454bbe37b857488d7113c23552eda57a11c2975c5e30d154ba61ef82e6a5cf0104299813d08ba062c3f6879190c21e422eac5d50b9e0d7c11a409b83ee026a972c34902e14b8e09e818aa5c317bc2f8802ca5bf0b4408652dd8892)) (q (ReplayFast.packedGroup 6 0xf9c34582e7237604bc14887171a5925b61f083ed059a542c0eb859f07ce07646558d53191200b40fe85f10bea34f415b8255125e33a46ba8d931b0a4b144b1846f199a25b43df91fb27a24e946d386091b621a1c377950f8e221d2a962c1fd0b4a139c25d84bd0529364e8f784b309620a52674c5a508ae13a2666c1d90c6a01b46664c8987c20fb4166950b1aa632ac0ec844f08a235d46c2803d0c6a01b46448d3d056e182c12a92451b261ec2644cd5308a236140368635089e35d401e85e703b20894114825319d2369c1468c890246123404b87791b271a3c666d35104664b146664ce984a6354c2288d85089e35d401e848b0bfe33a46c991ff08b5364e036863503b21f1499a82330d4633341688d932a1b04bc0844ce9889e35d42288d85091619341298d5300da00f4644829902460d141a3809719d236c43bd91cd26b1542e2d281d703b207fc016844f09d1542603186290bfe4afc04b55078e221ccaa82c1d703b225544a9802caa0707640008365022a042c649550182fe07b291ac40b24691dae2aa876b25854f5e324808127ad53fe1a38222a9fb08e41da8298a9f705941e081cea9f3185c30a8548a9ef198c2d354f5840207fc17354f38b5650daa78d1b9009a52faa67c7210b561f6236bc34f299d1b2636486d70bf553be26584c50c76476227cc4f9102b1dd440a54ed8b5653aea6a94e9902616f2a73c50929cb16aca6a94e3902616faa70c1010a1207c4a6fc7a50b81537607a81eaa9b716842ce8572a9b307c4a6bc7a50b7953561fe80d703c1534e3ae86cd29a3104439754cd8a3e15fc29e5455879a533281cc3df07b608eca2a4e1f9c3e41a41339038a99f187411454cd84760a42177c6ef0b661d2a175c2ef07ca0baaa4ec4092939532e11c8388a99308e4a63c7f505d153162d8875708621d32a61c0ef237153063ae85cca97f10448b554bd882246e426f8730a97710ac3ad94a8a973191c12554b78a52050aa5ac3cb087b1d7c21e54b3880a1d841d854b187961d8c21e54af87965232a56c4050e6107ce21286dd03e552ae3ad94a2a9530ffc1de843ca94f19f4a52c4252319528e2d885c8a943145c2e6549f88561d5421e549d82ba07aaa4dc42922e952663b08730855b0ab419d51e586f201f48f241f383121cf48bd81f2a3db03f48f654978d9e0d4aa4ac6190445524e378874aa92308e4174548f883e514aa46c4030879522e30e86190e65522607791caa90f1014a42c75f2859520e2088730a90310440f3547f8fc251f628385b88b9716bc2e5547b8eba50c2a3cc245251d51de20d8738a5cf0f2c9735475875e10e2a39c75f018951c68bc946e81d3145c2e340dd81d20372a37c42528a551b68bc945281bb0374016546b8b3a139aa34c61708d5519e36d8179071151962d084e6a8c7103c3ae872ea4ff1b741b7927f0e715186078813aa8bf05942a6484990921a92a2ec5b10ea617223e6c7cd0f51516e03c82eca8b345e48c654578a4a050aa2ac10705cd20363d1880ca8a719ec8c654518c32089aa27c21306a55136200942ca89714842b8544981da46e2a23c16506a9509603c802c826f04dc09d82c700de0a24a12544581e20b328c5d18b09f5510e21383b30871510621383b3087950fe202942ca87b191423d543b900a13daa1cc18908de47ac0f95437828e077aa1ac5210a9150ce0b5916aa8631b3c397480b901614e2a17c6cd0e5d50b6214843ea8571b7439c54298b5e1722a13c3c70189219e43392fea84b012406054238c3a088a3cbc79f0f2d08860298220a84305e436d8386a83f08e4173541d8c26088aa0dc07f08f950661e580c48763109c1d8843c8ff3018424b863501321fe423854178c164e922c9c5330b2647c402087f327114a2e0e1928aa38b06e42998041238a1172a0ac61328270124112541184d24e929a0d27309720654060527389724d023c1c61124e513369d98335103d0da6307861122210d9602e811d01250ad60da93a30f6600020c3c0432766472492940cb83ea11243bd877923f61a3c9269245259211c415a82ad06d20d940c387830ece1334065540f8ef21a3c415518980ee4622a06c1290001502e31a8232a8134e94091925aa80f0e2c000540580f20942a01c18925914bee168807725f60692a00c0cd02254ffe01a812324b64f429fec2e302254fee0dd93f9824600029fbc68f04660b4408753f58b621d2a9f9c07b24b94fc631b93ef8c261972986c03703764c3492953598a6e4d629f6c55303493dd603c8f74a7d718ac32853e98c5648e29f3c10314394f96064822f27c7060c3b3526fa4de08ca9f0c03309464e229efc33304114f2e30f93caa7bb09ac304833901264f6e3d9820ea77b014c9de532d8c164cb29ecc281044d4b3e02692cea7af187c02b919ca7ab01f41bc876ea7a7014c30e834f044d4f4630093a4a79f00dc04c531b8062017498d53cd827e0d140b953cb80ae11aa3c7c78f041d4afe1c592bea793045493c53c7837600029e2c60b27114f0e02b93828a8f01542a353c18c124e929c1c28127054ae631792b8a77f0adc06c53bd8516184c9ddc345044d4ee60408852a76f18bc41c53b3866a4eca9dac07f23e94eb631d93aca767182410753b18c16116a332c4cf0cc9207e40f83a48f1f1e3c0a753af812e497c11953ad896a) (ReplayFast.packedGroup 6 0x12b46dd462789ea330a003c627000e36ea91cc113026536ee34c8d9e9a03017466447eb8d32361a313c359000e34046dd8ca724724b940ec81d7240a35c42ff81fd04f219346c084510c82497401692770fd6014c6d08d6319ca189c0da92bf27f14b9632f861903fa167c1f38d8108a219042fd91d90d0e1be43a55239800e36ec0ec81d7240a35c46808007194e048c13c80312a1136ee0038dbb194d480626d8ca09b7734040038dbb1a7136f616895129b7709e49ff869900c201746cf8d4f2a3233226dac129024632926c4c123193135ae08e8123192535a609d91ba9aaf1a646454d01800e321266ac74b0d0d1c1613693d080b31194016400783ae076402c800718da31fc9028c7904da4f4434c91fb191621040ec81d7240a31e41368601252a1a8c64087051905001e0038d108fd70d6430c81fd0cbe0fac2d19535098e19042fd92770e261ac2003c27906b2075c0ea81d9240a001c64d8601006a1fac420884523f60e2c1079503065a069c0d881b7192e3254657c055252d1fae0ec81d7240a326c3008699252a1a8c6568ca3194a1c16257925c800f001c0ec81d7240a1a8c26d8fac89074804a984007824600c413c82b727a24ffc3da80070f12036202cc05906b10dee1bd86430c7e35621bdcdb50c8e35521a7c06308e101666c4827900b21dec1c591cd108a1c1491c40599b1209e41a785ff00b247344208699247254c494a86230c561fac2418ca31b0e362c6a5931b06f65014662448383b2120c6ac8db519624ff498d8cd08907120c6579277195a54cc67f4caf9a0a54cc65947eb9ace35a493b8d6a80b309e401b85ff08ae1fac22e92530a5e3434657812327f2025c0d3805900c207546ab92e519b501666578123012e018c9fc81b1034e075c0ec81ff19aa09f46808ce100b236ea680c1d51a0132be0ea8c95195e0d240b881a7038a026402f8c9699ab075409193f9012e069c0d8806319aa34068f281710692340266acce1102e33526d9c1d703aa014c0b74d89869e31b463e803d1b12094c136826118f231ec6d987eb24a631c49e98c8c9b674b5464786270b3e168c3f6924d0d32322c32193d518e615cc98b91d9190136266c486270c56323c63d92d504fa31e49e887b923fe1c126c4c03d0bfe075c0ea8651059e210463891cd23f6117492994170a5e323463c834900a605d21a7c5ff03ae075413b8d890ca20b3c4208845239a47ec1c58db918da31c401e941708ba494c63c852f191a014c1a781749b1309dc31186250c4e36f43bd8d891b7236ca6ded1cd0e0936ee228802c9b7300dc0dd93f92a05362664593fb19591c1631586290c4e18943118d890e0a322c6d9cc8f24ee3242382d2cd0e0a36cc6dc92771b751c1638287251b791c1630a86a90e0a36dc6ad95378cbe498a6c4c4511902362c6c692cd0e0a3622a9ac44f08a2131a9b3c1d703aa168c0b7936702d954ce0d893f8a70f20b40d49386aa63189c328528d83ae07642fb928caa5b018c137952caa5f098ca96c1bb01314b860eb81d925c1543e373950f0d6154ae1f683e703b218dc31e82e9022554a63d98092995732ac106435986b234824b6c05f0352024a1acc96d0b4a0d6402584e8aa4f032408c80d886b30d6463a55259a2a122c68f435986b23262a91c06303b2044c1718c9d2a43097c31a951086b30d6434f8d1e9b63121425593f31b0532ae3dc838b27f10d662d284e7195609ac30293a50f720e2c6d8896d005e07648fb835928124c6c0318061198a4ff46a54359aa4209ac30293a50f720e2c091802f06b2018c2468497012635c402a8ce51b4606d438b8d6286b30f8415d83ed059a362410283e107d6168c6c084a31ada01541ac8ce10a9a0ce429a8bbcaa4309ac30293a50f720e2c3da878902460aec01780d9000e0324a048093090a1c4438a8da3092e06ec6af93f31981547ea8f8d7f09523602a8fc493092e363a6bec7111af9547638b8d44aa37116c92c8096995732aca8d87111a89546e1f08732995716940eb81d9195554660ec93fc9a8335143888d40aa2f544c09952e380be06a4971550d83b254326d8c6951a4534f631e824c92db16940ec81d712da32ae90284e892db25b41f083ed059a16940eb83e703b213a4227802d03fe0ba4a8995152a0a34f46d88caa9a7b0adc15d8d3caa2b545416b82d31aa954562d2859f0b4632fc16a9202aa270764089550b9a920b4c6614db1993a324c64d82d305725412644c1d703b236c24b6c96d07c20fb4166950b03ae076464482b90576326c0fe802d0bce089412995130d423292a89c2bb08a2328c0ec81d70572326c9028ca1193a544c0368635199a31b401b848d2a21544e2f985ef24870fb41f39242aa23076408991bb05a204549d752c5a4be025a644c5a5191213a26d8c22503fa179c0164da787ee354e20c843699130f841f682cd2a1616940eb81d9089e48140168c891aa6139a6c9cce9097e36166c2825504d631ea6c2cd3104be31e26a9c4bb097a0a544978ce999d209b41308d3099d334ec12a8d5099130f841f682cd03b2075c227802d2a1616942738ce91aa632226bac6ef0add354e2f885e904a609b412a865d1aa133a60ec81d7240a341a644c1d903ae113c016892f0bea17c490283e719120a5466694f50d15333609791ba991324bc2fa85f107da))) (q (q (ReplayFast.packedGroup 6 0x13b469f865f24923054a8b54ff843254e2a77d205098a485a6a1c0310432001c22c8db70b4a075c0ec82b729de1de492694ff260e16942cf85a3267634cc0319517050a485496a8cf1105a350aa8bc0631b0a5512a7fc2b7006208641ac800708b236dc30682752a2e53fc27695391a7e197c9248c152a8b34c427786352a2232f260ac44f07c20fac2d18c1524c554e62d281d703b24c1aa7fc2b70b4a075c0ec94feaa2f086422c85a503ae076403194ffa60e34daa77c2b7055608646da800708b236dca77806300c2017c6a58d3719ee0a04644921500a6357c6708275036a0002a77c031043236d4907c30b012d36e669f8d67277a33aa6dbc5a503ae07646548db7056e36e26dbcca9190e36446c18db50b4a075c0ec8db71b734c1c69d4db780c6124c01881d904d613b404b94091b521dec2e787872a4e332ca88811305c6354222cc00708b2347a5bac6c10e5d11660ec81d708a22dd40ff802d04320d641f585a30c1a116432f92632492119490986e90d821ac240bc1ff27a111665ba82190b3e168c4298459050a205c96a857329de483a22cd30508b1365e6cb8d71093e363a6cbc4a3095235ba22cc21908b2366c34d8db688b353fc42981d903ae11445ba81ff005a00bc10c84591ade35846c782751b721dec8e692530e22365a22cd4ff10a607640eb845116ea07fc01684590d3635da22cc4590d36367a22cc02f0d36359c13a8db90ef647349d884591a7e014c67555139aba06ec6b855058e1e15caa7fc21919061a6c64553d18c1a0fac2d1865f0bf61c5438786b0a60f48142724dbd812e497c95c4db180aa338a6b5cce3036a35826b2c061260e4ae2637cd95093e35da5bac2190b4a2dd42724c158d821ac4385872e96f700040db8d4e96eb214c2368219000e0fb40eb83e103b232a46438d911aa200c4091825f00c21a6c6d48b751ae648141638d3b052a0adc52281351b6250242e7951096eb018412f81230062127c04b877b0ef24734347845b0b9e20e41198dbd199524d62518d9c900304cc5234219800e086468f47ef84ea359210cccd506b20fb41f083e70c1a0864163880118da322c49a951719021fbc14082e909ea544c63747ef991618b40ec81d7240a31fc01e83ed07ce13d46428c6f2a260ba43b7835d0fde4f4464747ef8cba12142aa936d191a1c549e98c7d0fde31c249acc8b03b2075c90283ed07ce18f431d863925c231ec174805305aa31c46478c8118fe167c2d18c850ade152c2998555182920064008d6b07da33541f382ed03b2075c1f08219058e48148ef85a50b3e168c49a86230c7a18ec31c95152a8254143a7825f29fe2e0433d9202926b54e44008d6b07da33541f382ed03b2075c1f08219058e48148ef81fd06b218340ea85a32a2e54141269515126a00b410e80530a96550412f806116222dd404b8b7b0ef205343478ceb276e32d249ad515126a550e12f95419aaa352ca9ec4f5197d541666a88011ad60fb41f382ed03b2075c1f08219058e07f410a8281005a5454a82551783fa075c0ec8451096a545aa9cc1d903ae0f841f68219058e48140fe83590c1a12146ab84510c76545e01682150cb95416099888a90030f841f68219058e33541f38801090a485c972c2e92a25477e0188037194120069d681d903ae0f841f68219058e481466a8d111a2a326401b80630246477c97287fb100247343c0809704ea343438a93bd2a723492972cd23275a345431681d7069e154c0ce8ced0aae346a8efd3ad1a2a018c0ec81d7240a344401b83ed07ce069c04a877b239a044c17492170502477c68d83b9259a074c9e98d249b1314cc3b5421986b2136c10c8d8919aa0d6426d821925ca18341f683e72a2e0ba4176863d242e19749fe8253050a54f4a828d2caa7f466c54655058e165412a9ec3e107ce10e2a8bccd52a7a545ca8983e107ce54fc1f083e714aa0c2c93e8a46aa7b544c099953aa5cb0fb41f3851525ca0bb46b5953d2a7754ec18182f914b554eea9d8a54aa7b35ac1f683e705da0f84a9e953faa2a18f41268285087154f652a830b0cb6291aa9dc30f14d52ec65d8830f180954e69ac92cd19c954d63059408aa6709ac13a8d32aa0b4eb46ab950523362f441888a8caa0b04546948d1524aa346aa7fc05d10721f141c591f71aae025a10cccd506b20864636523fa47e0362972c515237526168c892b8843331fc645860d07da0f9c2d192e52a6231ec17482d504320a2ca7f93bd191a31c42a7853717660c2c5bd4219aa6231ec16a8c910e4a31f40fe8c7f07c2168c646872f2a662614029821918e2153c29b833717e526160eb81d9005a5414187875f130954ce1f083eb283a32240298354aa630f841f5863d05025074644876f0d9e014c1d68354a5cb31e430583e125ca504463e95098e2e1c5439752e58c160adc01e87b50f721e248ff952708b631bc9d692e519014ff601a803119351b5e02986d699ab001c66a8d1ea4ab018c92a92d699ab18dc1ac865f0b3e0f9c9fe8cd50c6e0d6432f87510d0d540e455857b11494ff61f0870b0e0e1cba9e8c70b19214b962448c849aaf355c24684a31b01355e6b684971ae1001e1ac80071aae4b9426d848524ba4f449fdc4ad094a35c29e8cc81091631fa972c00725ca320c2538c84a5cb001c6ddc4ad0956363a6abc0071aae) (ReplayFast.packedGroup 6 0x10e46da81d703b2467c4d289cf1a1a02cc1cf88e092e30d64003845909b608241f083ed127e0b1c10a92e1042e07f4946866d0bf61144144828d07ce10e46da8319139d24fe1ac800708b2136c10481d707ce076449f81fd0c32012413f828d045200b4228897122ee36d44e7830d12c925c622884db03ae07644b88db5233d25c61f683e7025e32e417391771b6a342c1698bb0927f0d6422c84db1a22001c22c835909b608241298c99007a341c15b94170f6a1e24a938880927b341c68888f98086182c6cc94169103333465c42199a7e13d465e42099b662e0422c800707da0f8410481fd03fe0b1c674892f12e2086415b8ccd03fe32741f394f519260b4c499421983aa23dc2f881fd1936035c440851523de23e449e4209800e0824023802f1b66086464c8d1119ae1c143dc91ff2566346a10cc0491a0d08266d9800703ae0764016820904ee09b4130893f0176179c10c493f9b6607640eb802d0412179c22c80070a2a098413682770432030247cc48b1a6d08669708d071a16343411383ab0edd08262f384511702116400383590412089c10c888311f224fc6dad5251a2123e62d18519016a25344608d2d1a361c942c485491289086600383e7022a02ec18c82188413075447c84511b6611641f683e1058e08244b88c8b091624fc64c80d70a2a220a6d9cd1f17031164003835907da0f842cf83e70c1a130432e86370c7a18e497082e90e9e0124a8682c72a2a36cc5c08b650cf632b415b8d3e9b670fb41f382e906162ee433d8d3f04aa355221fc75f087d36c629781491b66338a6ccd1c908b536162778d8299431a646564459800e11642d281ff18e61392644c049191125c64b88ca09ad718f499c4d699a3234546a1c4ed1a45305668382691a19116660a845918d9320e6418c9888b3305422c80072492345425993f2991716942cf85a319460adc99d4c1588b20fb4a9c8d19000e0d641f382e7182a322ca8a9315191e00ec15b8cd50e0a1ed43dc878923fe350c920950a9a87549c662804b25c24a9a66acccb05a63542647cd3105a632f2645cc1507ce0fb4173845907c254e41638007191617c44a982b71a6e4a9c9244c8b800e4924639c1d703b2113c025802c982b0f9c1f682e708b254e468c8007194632746498c9b04aa04841698c1498e31d443974c1588a2075c0ec8c1525c200b48f78933016e222260ac5a50096139222ccd1918e211641f68c710b4a30541f09539058e346400384e507ce0fb41738c73024e075c0ec804b25c200b42fa8c8b0d165452646c4ef1979322e4448989016e364c4994c7383ae0764243893100964b8401685f50d1654544a982b7258d31c660a83e107da54e41638d19000e169464c812718e21394674812703ae0764025802d18e6322c68382b7041202dc4424c8b92c6320e15b8d0698e712442478d9c98e30d641f083ed2a720b1c68c800703ae07541f585a303b21834a959249009612fca34802d0cba0a3c366854d06a61cbc0b6875f0eba02cca9f850d115931b61f683e725c930562d28b25889e13924b8c2b71a6924c62778cc288b313bc6494219a2ea24ea104c1d703b224bc498802c80b31a1c38b874a800f0fb41f381d90432116402c8d7f19aa365400382e9022613d466340078432016464184591afe018c1048db5194a001c6db83ed03ae0f840ec81ff12e22c941638fad056e31b41428d6118e23054016844f1ade1234a9a4c1580c6305402a848d1add31c66b08ce31ad654a49ef4c6d9f5a0adc6bf897103fe075c2cf85a303b224c40168c6d242a4b542bc8cf91b32156c5b74c6d9f5a35fc0318d612a3e305615b809728121dec30591fb1ade4f7c6d84b258432001c22c8db70c7a33541f683e7050209346b482ec92e3018c0eb81d904a609ac13a8fad1ac248149de921525aa35bc6718cf91b3212349c342519ada018c27684ef1aee330c32f86370d160b8ca908d488413075c0ec93fd240a477a02cc2190b4a075c0ec805904124c1c63c420980b231b422c8c81000e08646db835907da0f842cf85a3040a0adc163820904a609a46c28c7d03fe18f490a92d518e615e4647855b12e24f44592420987c20fb410282c700b231b415b8359000e086422c8db70c1a16940eb81d503b209446388c8b0cbe18dc9248c15089e0154104802d246224bc0b7817507820a42645cb251901094622c8c8104a22c962768c8a84a30f841f68205058e31b415b8359000e086422c8db70c1a16940eb81d90cbe18dc9248c15089e08249188465190a00b44b3853519221c94646420987c21974a84829080b3086422c951f043236d400384591b6e075c0ec80591946082412f826b193a53bc64d420983ae07641048c9b240a477c2768cad09de548c649420980c60d643068035012e1dec8e693b1194213b4656865f182a327427786352a22324a02cc2190b4a139410c8d4329fe09ac1f083ed040a0b1c02c844f07c20fb410282c7043236d40eb81d9041200b409d888484130f841f68205058e09ac01882191b6a11640ea805508ca11a452e8b2517b604d41288ce10292053400087b304110946135803103b2018c2769409012e173c3bd91fb0412044ca88814d19b633ac11c825080b3075c0ec892f12622dac02c9248a9ff086400384591b6e0d642d2859f0b4653fc99d80310c1a)) (q (ReplayFast.packedGroup 6 0x16469087ef19ce20dc674821927fe3282674d2d31a4132366468fac906f001c0428295048601f4058805b00b24ff469087ef19ce025c3bc924d0ef647ec00f8d3b1952332c67e9417281213d44168d730c1236a46d688371b55339e6398d8318fb12ac2528d7f09b635b2639c499092e3672400c0850162016440092650162021409982f914891fbe1f3800700f60fb404082e71a421fbc10b805918e631f46678699199531f621c87790d1e31e442693b71b5131e66a886991aa931ce69084db27f624d649a8d728fdf001c3f78dbb1b2212a46ce47ef80f601fc040805b00b21fbc6548cfd1996354466a933a8fdf016402d808100fe01ec3518183998e33e46528d4d087200c406482d3030510e698d8c98846b35341698cc680b33484129823500b2217c3f78823000e0204129823500b21fbc30c8823000e004421c8227068e217c03c802104f2332c6c1861907c20fac2d184f51b52197c32192630d6249dc39747ef84f209ac69d405980b231d221cc2790fdd08d6129860d18e607f44118007004208d431c92db00b231d463c843904ea359a21cc05904a631cc4118c7518f2001c21c808119ce01e427a8c7c99cf09d46af4c7d84ea330263cc70f046b31e402c825318e6208c63a800700fa01fc03b8439046a550a63ccc7900b231d431e84390e2e366263ccc7304a6208c00380110c1a089c02c8c7518f21c5c11a83ad1b320fb41f3807905da092a63cc2530c1a31cc41180070022089c010805918ea07f41f683e707d6168c1c3843900f2092c176865f0bf61b14358443984be10e2411c04f104531ce02c8ce718f201641348c7318f9339e135951d2a65335e1f683e7264a516c96a4c738e2e3242626cc73189a321a5d8cbb11acd322604e92fc98e731cc6a882591a7531ce13382731a61313663d825b18f130560ca81cc976313d46604881838602ea411c619058a08921bec9a5176213d46ca405986fa342c039805904a6001c6448c1486fb016412e8d0c80b3094c2cf85a300b2069c0e481c7189a0df40ff92d518e615cc4408823242636d46768d151a36335c6888d2900d63622411c1ff18e6071c0e481d703b2121405792e1005a1dbc228835d19da345466b806b1a22346c2ab8822910318f41dc876e86fb01640e3859f0b460df4440950524e50df6626837d17ff46ec49ec12b000d0df66268059038e094c440893d015e04dc970859f0b4615c41f683e707d60b9c345870f071a0df438b8bff1ab524f649e80ab25c24ce249ec93d017d313602c81c700de01cc03a88810b3e168c2b883ed07ce0fac11a870f05e20e341be954117ff31346628d8b1b0e360416c836b0ab22ffa626c3e70b3e1d3c69184f5199233442ab836b17fe1a04626437d996e364c67b405980b20df4037807300ea01c46798cb719ee09849b3437d80b2094c0eb8007008a03049708c8919d233b40ce819b06fa339a674c25319d24f54678826d19f932261628c88a6cf33f411a8d9389ea33fa673c59f0b4612e42b7405980b22c1e008893d808a001a22cc4ef197104de0eb81d90be617d40164059826e2c1c673805900de01cc03a81790b3e168c49e405999ce04dc583817904a6167c2d180c101761164095805919d212e449ec57126ce53bc12a869680b34b840bc825307da075c2cf83e70b4607640ff92d5049a00b417684510be615e434b826d00b224f2673c137160e094c67380c118e607fc6c94ce782f2167c2d1806f00e601d467482350e1e15e434b82551a9a2ec465f4137960e094c30c8441044e08941a282c5000e01cc09b8ce7110136c631f868a99cf168c25f854d28d104de162800700de01d41f383ed00e60b9c05883450882094c0ea85a30a9e339c11a81372a2a028c5198a6f143a33346d84ce7800e01cc440413787da0f8409b80c2960f2c1c098800700e60f84a848880960f136c0bc82530b3e168c06180bb098212dc039857126ce152ca7782611ae6339c6c18b071b3953be2d1854b0b3e05e42b88d4f1a96352466d8b078aae14cc0d68b06a70f0b449c353d180c600dca8d53a98ef6473422d478f8c120ce43c747838c761e0a9c3c68f04654cee018931b0192060e0c18778a60f097c16981af06be0d9492f822ea5cb464492252c782624ace02280bea51b075c0ec81ff010200b292dc60b0086496c92252418b4a07540ec80fb00a2138a902c259012d060e0fb868f046608bc2ec8183001d467e2778d14a2ef365495c8d4c9b6f361c6d9ccff1aaa08246cf4d9984be356a6c2d22b1a8f460421b4ccd97622692641c08127512ec62788b8189de361a4d2c5a50b3e168c663920309da33124b8ccbf1aaa13c46a6493f8b0a05fc67d493d999636146c848819a3e0984685485f84be09e46a8443984ea351a1acd27702ed08d600f80210c6e4f4210bc64125a5085624b885e841306c42ab87f88163001c64c8119024632e40378c74800f02c400384591932046444040b186b2001c22c84db0412085405b80b107da075c1f081d9042e00b40fe82c71906221210bc459000e085425b835909b6082405c80b709821214129887b1932344468f8d150bfe24f412983e107ce09fc1448d0b087234340368899073208d210ac359000e116426d820907da0f841f3893f058e085c10a82130cda07f4146828925c24a342fd845112e2) (q (ReplayFast.packedGroup 6 0x197c00b801906b30f84343835908710dee030822b023a025c3bc868f25722e048bb423b8022001c04180851a4208ec11587ef00c218ec027804d00a200bc00b80110032348430680591b2e0dec39f8cd919c604a4400c84d012d1cfe0288d9700c200bc02c88010ef61de48e6868f2572116c02780591a42173c30582331a7e0b4439f4801812e4c640948d8e8e7f005c00c860d07c2197c2fd873f0d110dee6cb806100b2348466f8d351ade35c41bd8129263235949ee87791aee35e4347865f0bf61aa46bd863310725444661423b810600448fb823b01060044003804f009a014402c8801025220a438b8d9a9003020c0088007009e08ec4008051005e016449a8817192e06dc000877b239a47ec64d8d5d278a34ca64dc011000e0144027802f193634d49ac8d409937016463c93b31afa35e264bcd711a72358c63ec60b056931e630593a296f72dec50f814914692dee0a6814b142d205e2d180110c760064690859f102d24d60418011000e08ec4008d21009a18ec00c859f0b46339449a8cdd102f0a1490a881719ae15cc8eb49358022001c027804d19b2014466f802f00b206ec000884d8ef647349d848299ade338c7d68d61271a363a400c23b01060044003804f009a0144017808500b234846a48cdb1a62182c3f78d4d02522dec3bd91cd2712353a3f7c63b0022001c02781d70b3e168c25a920926720a441e6870f076e066c2b9437b836e35c211dc011260a020e6908083047613849fd823b0106348427089348477347c0418d210d4608ec01b880084771a8c1bd808300b23484414823b00b601ec26f884d1a9908ee41486a306f6020c69087ef047635340308c7884770fb41f3821704760b9a63cc62b18f12136663811d258a213263cc0591a420fb41f382172a220b9a3f7c8290d46020c02c8c7d2a2a1fbc02e8c791927047404b4c798ef21a3c96f8c7898fb03f43f748298d460dec041882918fa020408e87ee98fb0204a8c893718e70474663493789be3482417c11d196920a6041837b08a24a3402686a31a4220a426f8ce2905301641bd80830d4634844178081012e000402e81b71a0254643f7c6990b4a167c2d19203047636523b8c0611a150dee0418d2106f61dc43f5c03709c234423b8c0591a4207540ec87eb0d461fbc08a84df01f620a415582c50fee1dc47d647ef8d46016469087ef00c6025c417c77b239a20a641b88008fdf348426f8d7e8fd7348402c8011009a03ac3f591cd106e1a8c40047eb8fd6075c3bd87fb012e026408e81a71a2a18a423885532376067465a81a9196d1fae0ec806300c201746a58cc505c604223b8c77110510dee041837b1a4204a434c84df1b290dee04187ef0fd601646908063012e1dec8e68699106e0dea400c4df09c235ba3f7cd21006e1a641bdc4e11aed08ee09691ba830b04b40874083800e020c03c818518f20164003808300f2061469087ef19ce08ec1bd803119410dee003805b0162016404b87790d1e4b7c33f800700b201e403b8db68477001c02d80b1195235446d480311b7906163f78d2119ce020c690865f000e01dc03c87ef00b602c402c823b030a328c6a58cf70062025c3bc868f25be4ab41688db11b15061602c80b1000e016c3f7808300f201dc690865f04760dec0c2863f0fff49dc659437b9a42197c02c8031012e1de4347924d06f633cc96f82d11b62340c92a8cfa86f718a4690865f105a4c5c1bd92df05a236c46d0437b8cee34841bd8d5924ee356a11dcd831952354467e80310c6a20bc04b8dad0ef24e1c6d841859952325c64e8cb1093220ba041c7ef030a020c11d8d828e7f10e440081768873167c1f383eb0b461ac4392874a8477331402c8ca31a4231f498d87790d1e4cd46a58619000e007c008802107d6168c3f5865f0c86498c34586870476089c39f8d8c810706143f7800700b602c402c808309321ffc03e84390062025c3bc924d18e624dc34c8cce926f01f465b8677126d31ce003807d1a42186400f801100420fac2d184f5126e33fc32f864324c61a2c343823b044e341439fc6c90e7e1ac249bc62900b608ac690801f00420f84416931706f6367c6d0865f06b110e6314849900b2324c64b84390ef2493498b8ca68fff18a424c800700b634841f683e705ce24dc0188c93193a213427a87c5195a1ffc32f84711b62329c2aa8cb0926f0f9c1f682e7000e126402d80b100b234842d2859f0b46025c3bc868f126e32fc95c92030cbe31cc6d88cd098e7495466449378932001c02d80b100b2025c3bc868f07ce0fb417384f500b2126469093352a82197c345837b24aa353a41bc5ff08b5020e003805b016201646548ccb006231cc04b87790d1e020c67e807d1aa207d631a88388107332c654800701621fbc042817903ea020a400c65f0e7e1a220facc7309ea36a4321805b003e0084690865f006201641f080970ef2493441683591b5906163f7800700b602c402c8d2107da0f9c9fe8ce7012e1dec3bc91fb249a20dc224880105ce091403e823b126e34ec6548ccb19fa07d4a0480c90ece173c0c28470926f1124058800700b601649fe80970ef24934314847119d232f464d8cf1019206140c48937001d33a6058800700b6180402c8d2127fe1a8c9e89201194920de6c18c8b105234da400c0071002021414a824300b6) (ReplayFast.packedGroup 6 0x1c03a806f07ce01cc1f682e7016254541288a6d14e211bc6454183960e34842cf85a309be18bc27083eb25c201d4039806f00e215c434b85f71b6a18dc0c145f783b2075407d82ab00b208ec2fb43eb9a422c1c270862f09be0fac39f80bf017a176c228928d079a0a4a2edcd2103b2075407d82ab0c5e01646da85db1a7635cc11dc60b04751cfe5838d2103b2075407d866d09be01d4039806f0e7d0fae5838d2109be4d2c23f83eb087201bc0c143eb9a422c1c31784e103b2075407d867308fe1974147934b03ae0f842cf83e707d6168c05e8d2d0e221c2c2a483530ade0e140ba81a503991cfe921818286fb182c021837c8c5f07540ec82c501f517de2fb8d6c8bb707540ec80fb055611642ff823b20b111663518d6e8477010c11d437da6b20ce49c5437b9a32116468a43598c6a01b4347926e84a302c41f683e114aa291c14682c68307060c2d2859f0b4636546c384ef2405060e1f683e705d2060a125cd6f0242330a10ccfad024232f209bc0430c164912028cd21026e01446ab84db2a3d060e0878ccd134a13d46bf408389be02c2028c137090a01440418d2107da167c1f385a308a218ec9468183000e01fc03d82e706fa545410c847b12e215cc1258d950952367a125c085026a0f9c1f682e701620fac387838314d2092c2788cf906be3582125ccb706be330210cc45100a24a34690813709b608646a484a31a9d086602c8083026e1144028928d030602c4003807f00f634841f383ed05ce0df426d82510c76121410c805b0b3e168c125870f0ae611ea125c24b094635dca898d64849733ec9838d628433330c2518cc8830704dc69084e10106060c9d68d96830734842288051251a020c1f683e705ce0df409b8d2109c224dc6378d19093e13c4661413780a23484041805907da075c1f381d9026e09440c18451251a12d49d682e7042e54544c4802d00b601fc26f83e707da0b9ca8a898713160fac05880970ef61de434782192572327465f8cf31ab6092c38b838317f908662d2859f0b4632b46aa920327ca33fa09bc1370307086468a41378306014402c8d2108a24a342708359026e46ec08a87711a22114494681d903ae00b40fe837b006e025c3bd91cd2a220ad62e7845a826f1144028928d026e018402e8cbe826f0f9c2288051251a0fb417381d903ae0d6401681fd026e060c0418d2109c218ec02c868b05690d660c180831a4213842288051251a01641f683e700b601fc03d835905ce0df4a8a82b510460a2c2ed8037012e1dec3bc91cd0d1e116c8bb85cf046632fc2788d548bb733d46a48d771aba18bc431437d8c764b4a15ac359056a1a6c6b79177006e4b1215acd3f056a35da1bdcd311a920ad601a8800830708640288059000e0ad402d80211afe4a3403f807b03050ad6003801f004202c40288d210106183404283ed07ce0df41bd863b251a01ec173813514da545432f8689056a17ea1bdc00700b602c410c808300b20dec690437da492001c02d80b10432020c02c8d2109620dee6518031012e1de434785db00b6361c95c8d4b00f2333210cc08300b234840318219006200cc128837b01624ff464a8ca5277a329c64f81bb00021de492692c3196218e427687ff19590dee69087eb0431094626d84df23bd0866690821909be094410c846d00a2020c02c837b06fa348431381ff03ae076403c9279005a04542278d4300c6016404b877b239a35bc9d88fac8c4f0a04411437b80c60fb41f382e90e7e0dec636810f00ee045404b87790d1e49348bb847109da3554a018cfe86f711b44d28ccd06f635322fbc9311add0d660948c7284a3020c31b8d210cbe086403180510c1a01641f683e706b217dc3138115012e1dec3bc91cd0d1e1a2c168940b0ece0b9c931877d2a62137c12893b1191909462278d210c1a197c31b85f708da09423bec44f00c6016469080510432189c08a82ab058a344492d8d0684a309446b7476785c6342a313c1d503b219d407d45f7804249b21acc6370cbe17dc2fc83588433348404182190bb710e4003424b81924f8a10cc06300b202c404b877d0faa1de4347877b000e11240288d21010618342d283ed0b3e0f9c2d187ef05da189c31e807d102e173c2ed862d195a480c67f9409019208643b3828127b204f4125832d1b720d740d783a4902f018c04b8779249a11c440b8cff0aae367a40bc4f5196e155c66447ef80c602c404b8779249a1a3c003807900ee1cfc23887ef257233cc2ab8d4e8fdf001c03c80771b651cfe31686351aa9189e23695412a2a502a21cc01f0042183432f86370bf61a1c15ac59f07ce0fac2d1950e8477116c8e4924480a30044003804f009a0144017808300b20fb41f3823b0e7e18f421c87ef102e0bb41268285056a018c5d888290c4e1dfc10c46278c4e35da414c011000e013467584f519691dfe63c81b50efe1ee215acd6d19c234dc6628d5f0c16047415a48178022001c11d843924f204b46b447ef8022001c0288d568873020c39f863d00323484306865f0872498a39fc7ef0476005c00c8d210106183439f80111a963554636953c8fdf08ec008800700a2020c02c8d21045601846ab87ef18da545440b87790d1e4ae411986351b0d205e0088007009a00bc04b8099023a20bc0db8cc88fdf005c00c860d0e7f197c31b85fb0873))))) (q (q (q (ReplayFast.packedGroup 6 0x9c47174d918632277a6c7cd6306320c146054349869252fa6c6d1a5086d362e15082c89b131b3c8d547978f2e07026c1c5ad1b05361e2d683f71b0705240ef4d8184b63ef26bfc19128f1335666a8b9705fa302a6b1c3bf28e50cfe203833f1ac535f60a494cc9af717bc2f986869af30064015816e858b0b141a94d67884a0c7c1c28d671a2b1b6c0bc8d149aef09d413c825f20f133a612e8e268d8b149c37486c519d135ce07e917c9adf109495194a49adb3f341b08fe09ad319ec8144d37884a34da6b3c31f070535960d68dec9ac70afc1f74d618176357402381ea9abf0b548134d5d808a02ea6acd2ab00e202ea6aac425160e06249514d5181fe3b8a6a7cd4f04de098c7d34d4f9bfa095c6fd4d4da01e4044349900c86830d041f74d4b828a073a6a4d0e11f42350e0d78e7c9a830c7c37883849a6f0a8417391b501fa19dc69b81f09a7f0bb417386431a7701cc3b743718f9a0dc269cc67d19b234de8bd94a48ac315fc2b04249a9724754124807d0ae92bd657a83a307322e3a57acaf5072e2b2a3a7c6ff0e9d34d60808ef49a670fdc1fa8b289a631b4c0b283569a3f18fc3814d1ba37632e268cd1a102ed191e32382e88deb1b6437a4cc5998a21ca68ad2a30e6d34468bf91790e6e50840f74d0b8b4213a2671c20319c5340ea5291ed03e1340639c8cc499ff01bc05f4cfd81f207aa67dc1d3039a01c405f483d8a4220f20b3c16729b933e607f842103e133de0ab8167005933d6013810a99e745fc9154cf18bc24baa676c3e907be0fb466e4ceb8992136c2634ce986461ac2644cc891315339e1a9835500a60892672c6ef2379338e190802c99c31184658854899bf0c4c1868b708b4b169492084e699bb46bc9ad83ee99b7106465f4cd981fe07c266bcd4724593356189830116fd33468058ccf89be07a2357c6af0bf533362bf8f66999701cc1244cc982d607aa663c6850bf50a961528664998b1fa421b4cc3a3224c72660c40d01f20b3265fc10103e132f62049432996f06240f74cb18b42138a656c1650aa132a615091728deb11842a846eb8dd61bd42fd4ca7883a50e2652c26b2811328e01f93dc8e771c8439d4ca189824cfa64fc061260d3276030952e9937125ca964c9784da4ffa64ac0432709323e14093aa991b1014a5a496d806625b242bc11910ad322e1fd943698e709949f44c6f880e513a636c03f27bd2ffe01d93b0976301049c44b8180ce4d42583c41f28551cfe205873e84a301d41284a9980864ec2536c06d28150da6306836894d31014a4f49a589464b324c5c04126b126260e291e4930f01c49454343809e0d0a4b8c261266920b6035882c83cf100c0f344f98c3213e249fc451251924f602b937e926f1014a4c4935851a5052498c0812425219602b929290c751bc90e916c909b102c0b286d906a920e611c928e834716c40d14739a2fe45e40f783630e7120be369854c905320c42de48178b5616f23f7c5070fdd200620481e68fff05fc0f747ef8b0617023f5c7210b7e1cec418867722fe4a1407e81f08fab16f43bed21d0e711dc6216941e8ecf166c3a1c6d328bd1cfe367872c8c5f0ba417680cd284917de2aa8ed88bb710ac218810f180a2a3407f85db0e86463a2edc42b0bb6528c62945db885610c46028a8d01fe16d408785090a363ba22d1c6750e6115c637692d889f3013c162822888b313642d344398a3e13e42af43eb806a1804432437b80c24b7a128c4b7258d092e30c82c3044908ee8e691fb265908d625f9300834301c409f81c30341086610c827904be3c0210ccdd504c237720c1c65f0c821a1a054c01123dd020e23084ca80a3014463a8083015201bc49e40a99a4202a411d807503063484054823b00ea08646c08cc91ae2136c2778d8e8433348404180a9047601cc050807100ea08d426d8218846b167c2d1857107ce0fb41738059049635fc11a8cf90aae2df2125cd21091e129c6628d83087213c46c3423b890a2c1c00392e109be13848f7823b1b0235fc24d8d6c847708ec6b8848f1add08ee24484871b1d086668881839a36122468a40a981062c1c02c8d2103ae0764054800709be060c65c8d19043200b4228919e843332e41f381ff29ea26241698d0a83072c1c0eb81d9016e060c016845106f5060e1f381ff29ea24cc68582d3197102a61f6859f07ce168c03a80a300e601c4050809f05ce15c45bc93530ecd020e58380591a42075c0ea81d903061214041800709be03ec31784e1055608640ff802d08a2176c5ff82870152220a10cc083000e49e40418007160e34843178183090a13840ec81d501f60aac26f805907da075c1f382e7015208646478889111600b210cc059030612146908b070106001c26f84e103b2075407d82ab0bee08ec25c84591ae502a6125823b0431020e0c18485160e0164690859f0b4601d403980a9014e01bc038857104a202c4041862f09c217dc34b425187ce0fb41738a471432293c0bf8766830701640c1800701620f9c03983ed00de0b9c1f5825100ea167c2d180710ae2348466a873f0ece292c0528a988ecf33cc1698cb68e7f36d426d82350922129c6c043eb80ea167c2d180710ae229b45238a71014a24fc50e42518306001c03a859f0b4601c42b883e700e60fb403782e70162016469084392a2a09441468a4684a3) (ReplayFast.packedGroup 6 0x48c7494ddbaa32376c0918e96952f535c54b5479a8f237440948ee8a13b09cc12c909caa3b54745cd857b173954762c385811745546608c811d1b91545e1fe81deaa2b102c3995459a8b220c2a89c30706262992a88c3e307b60d4aa80c1fd2a01543e20d873aaa1b0ffc9384cc988123322a85c5250349542625290fc952f2a5c512550587ee0782a77d4ef2206123488f550184020b22a7fd4ef1ca6122c73054ef8932129487754d78b1a161c51353958cce0142294c52927295336308846aa98f2d842c48aba9c87390c57d858318ad390e2c4857b15f9370e7c290df06d641da6bbcdc3024e38fa364c40b0d921cca67bcd7719ee098413b8e2499ef35dc717825d1c85338e2048ce306aa0d4c0fe8cf6a97307f40ff8296a8d307f4a3447778eee07b2a5ac30111120bd44424301861a0c044a9549f81d600b2a4cc61928254e561909394a927535c0f65479823a04847025475901214e2a34c1ff0521517e88b9131093239aa6dfc11d023236fa851c075009202fa83cc7a503dd4176a6b81eea08f012467f4d93a08e41e482e825b04e6364a83cd04704f609946c9505d9c2e099c8185047a08e417412b826f1b25417683c82591c85411e823903704c63872753cea720ba096c1398e2ca0bb386c13390349d4f417473982592145291e5238ea702463812523c127025236fa17eca4705f950968bf922ca8470b5c1698fc685fb508c17e942516d1508e5d78b77061229aa523d423148d516e03b806f039d513e07781e8a8731064a1bc5bf0f4a07c2a19c26114d950c621094d8a85741dc16a90daa84b0bcc17b8a48a8431064a6c4a47a84229541838a46a8470c34180831316c92a5e2c48a96a8430bd417d8a4485fb0bf41798a5a84830ee405986550481507e93792d1196d4f7600e801102e9492618e81472492507c12c93dca4930c741fd8147245a492419d541f884a05f41b6922ca7171acc9c55415863a4eaaa05c191048a0e22120c241053147268e48c788eff00dc3bf540981321ecc92247f5876e08e43fa87708027004c008810aa807012405d46afa3421abc2d353ff829230d29fec02502151cb633886cb0e59474621591d08f9b0c7420e87cca7f750bc9c352ad831a4ab293fc18924fd33f62068cfca53b05f47b651bf84b639b26dbc41f1b6d46ee35991be96bf051c5af4d03885a340a110d423292a4a74432822123754fa60a48f3ca7cb081c7dd53e3a846525439653df81a646e29eec41f02fa06f60de81eea7b31014a2153d5863a46fa9e8c405285d4f163f193b7a2f248029d8c14b29994eae14f83f90ec94e8e1db8838a717051419e5389872a0cf29c3d4bf29e205ca9c2c6550e3d34562168239084a20e468a8384a307460c21b518f8b46463a5bac40f16e936e6012801f1b71168e20785a2a6ff46049365277881e0fba368c6d124ed46fe1fd91bf24dd4dbe012801f02110dbe1ca836ea4ab0fec0a3925519154d9e8bf92aaa427103c33a921323554d6e2128cd6a6b30c9c1c24d37847210b469b5353847210b48da4cc588363312295c52b0d6132562998c94a5eb4bd4148535186520fba99fc5f10bea1a1a041c65b01054cee2139474a66b0f24a39532d8d9a46aa5afc14b16bd36361cf8d8d19150a4e0fe81ff05254c6e33d867f183546fe0a691bea633060493f5307864a0e1a982c7b10d1e29b2970c50b09ed21a624b863510d1463e970918ea5fb0404a8052eb8d9a1c6a970c75f287e0c441828bb6a5bf19bc365872a8e9f10bc3a752db8e621cbc334866f26dd0ebe21383af087513ee33f84faa5b31b3439552d58cb60a62966c42d04720ebc96687ad10e21cdca5286db0cee531a966c3af084a46f40f780fd02f24b163b883e91071367e6cf87a0a55b0c9441c527f883e49fa955c425197d4a3630c928c86ff0dfc17352a3864a0fba949c613044d4a3602482269a0745fc8bc8d1107d2340a945c61305954a1676c85a1246149de23386208d871b443618cc6a4df0fec2d6814d03bd49b620a84369a0710946815265808e05b265bc41d196d498e3cf81dea4b7015c9c052558f421f2e3e5833a8f9b06241b787cd03dd49263e587a8a48710a421d51bfa37e0cf2920c015003a02ea909c2cd0592013c9ce4d819b023f5a904c455089e15226c7c40b28611afe6c4918f1b1e1ae6214843d88160efc21e45d18d7e174435c520388523232900c41b28a5331e3418cc6a3df102c6738732a3db0d540298352a3cb339c39651df804e006407d51d7884a07ba39cc4250e7146f621281f0a37713a42d0854ea33f19ec50a4af595ea310457f839b172d183e309860f06ad463e18c917786222f5a8b9c67701fa0baa82cc5211db311842a54dbd86122e5a662ccc5231936ee10081ff05d10db63e6836c9b73042ca7a4db78dba1cf21b3c52108c2152214ed179053a19dca52429d8e4210748bf917903e20d9c07e87d7053a0bb26d9cdb300fa0b9a6dac41d197d0d9e20f873706ce07ba6d9c2ed05ce190c3b74db188161b3c6384dad9c1237f412d8dfa86930d24a684dab8d9e1d44a6841678812059a6d4c79f29a936863d48d9f8f3206fa6ccc6d31b3134462128d109b2f10bca494cd99b2e33626cec145297d36660b591869b2f1eb41ec4ce786a6186467341bd8f521e640de4d9580de02ea6c9ce251c2a)) (q (ReplayFast.packedGroup 6 0x122411793031cd244b414686070a62551c02193b30f7247fc22f422f8e161c1cab79585000e1c3c00180a909460d7c117828d1c250d7e38587072ade5614003870f000602a424484a3225a450caaf8e8c845f1c2c383956f2b0a001c3878003015212241298531045e551c7ca83350ad108be38587072ade5614003870f000602a429886070946094c1178043066a4ecc2b487b10f6e3e6c3478851275a1aec76e85d7170108be38584850c7211fc71140a9845612148859155227202a4aba8e7d224a4c0c9d6957b2aed02a6129828d20ce010c9d987b10d1e02a498191250c6a29b45c082d12ae63c8a054d3b30f621a3c7d0882b06be01a489284cd045e4eb4169902c8007094c24284ff220255b4146828724e64c0c2a980a90006442c8aa90671f42010c1af806927661ec434792b9045e454c16993f31e45000e24d911520aa43047c787d106be01a40d9879100061332054d08b093642b2003d5850e16001c05487b50baa42b23dac7b5091e1f4cac0828721311f4e11a84a9277238e23dad0a10bab0a1c9dc95808153001c38580a9201515a60d983a481531c2c80b870b0152123c80040a9800e5614383870b1a8602a42b48d9b1b463514254828d192115a63858707000e350c054848526063414ac282532ade557431c82350baa39f483381af03fa4f2c29783a5066e15a47ad45d58e161c1c0038d43015212149818d052b0a094cab7955d0c7206cc2ea84a91f5a07f49e5852f074a0cdc7aa856988f6113c2b445d5846a1c2c38380071a8602a424293031a0a113cac282532ade557431c8e2303fa4f2c29783a5066e37b423d85698dd215a43da85fa874b0d7c1d287d10fa61a3c2ea4d43a2aa450c25482351d1902a6ab7870b000e12149818d0506be5614129955d066a182411a80a908d614bc3e983a50366350a3e9c7d30fa2213c34793a09a0b3e6c7d084a9046a37e23dac4cf0a8502a601780552afe1332003ce990f6a4eb4242930309ba55bc38580a91a0a334c9dc8d5b1bbe324403a80069bbf00c464f40a9890a1ed46ef87b5090a18e40544e998f6a13743858e9927723aea74cc4dd0e163b2cab784850f6a4c0c74e81b319661c1c768958504a60d7c6ef802f00ae133475a4ddf9b9e5574383863908d6134c2a195709b9f15a4a1e47b589ba5614129956f0e1e1c1c38587b51b9e0a3426d82cb1bbe3b447628eb51d9e3aec19a86090c6a0ae410587b10d1e29b45c08e99025e0314181830514b5491e01d82b72a4e1f043c585cf0f725042816cf2303663b726efcdcf2b0a0a343858ddf00763eea6efd55d090a373c025846b2b0a1c2c383956f04a6377c816852f24d1174642885d09bbf5614146870b1f75373e6e7870b202e125c8004dcf8e16384a3e0cb812a4e1e243e047bd8f7a4b223dac4dd04a6121414392172afa561c26d87b51c2606ec80b47b59b9e00d49d987b50f721e241c58ddf092e018c76581230125377e01a8ec502460adc92380929b9f373c744820d056e00ec3da84cd0f120d74a938ddf280a1a547455587a2aa3a3424b912cab0b1214ac1d55d0c721972ac0d5812b0644942499138ab07125c254911cab0339f4738848f1cd155feabf8e7d037237b2abfc1bb036a3d6aabece2320ce125c82d556daada447487d849b224955ee2518037215a327c7d05579a1f6128c89255779e46128c7865101a202397473e849b1ce14406abb84a909464402abbd10b093e44e2abad5751cfa123488555758912125c72e556daada442c2439138aadb11b4247956caa8f551c8335573825e043aab8d18708f54bee1ae92faa62300c412f9310a40b00d4902526b8c6a49aaab7c70b0e1e3f82ab6d10109124472ab5c3350572082a860d0c1222a41547c7908b03660d7c19a83a4a7431aec2eb93a0aad3417c86c914d00864ecaaa5c2b9026d49a619a954b2765083e934820eaacf11bc7305565866a4422ab1cfa91f7a09646ff5561a18a42f42518e3caabf01d48fb555d8e164b7aaadc79f2ab320cc8b6555784ae38aa90ec5bf243a1cdaaaac5a10a91554e2d7944aa567166c2e2401b80364acaaa8c0730499470e29891c2aa9f553c0dd84a32181553e72e8e4d091206cc73493031bf1553624681af224a4c0c7d0554ba4d21742aa4c5490b361722aa3d05b09124152aa2c17d083a4172aa1c7610e5d550664592d10ffd4c6618e9318a88f0c7c1d59446aa7f1d7ca5655158d9e5452a9ed2270b8154e62d585a9147a1b348d58a3127a254d61878a38a7a31d7c9e8553388621d22a98c63b08f554be90e85c0aa5b19a433254f38cde1b54399518b8206462a940c721053e4a04a5352ad87f6077a6a0c3ad1a811bd60b286f487d709cc1f54c9b806a326a396c40f0e5936ee1da92ac8a570feca794329865214aa1f6c3ed00a2199c1f082cc819701b406547eb884a1faa317cdbb0c5d2e360bc8b8ca32f111c8cb4af9aa5a313c2c48af8aa5b16342c38afaa6a3075c9a85459a8b216f2a95cb991aaa2e2224ece53093a39caa92c19525dd548e20983eea0e34874a5249ed9c7627b42bd89e69a630f146984e3b8b02161c4fc452982a614a2674cce920e2097c71d4ce984ea33a2a90c25d1bf9547e20c87feaa330b5c8de54d797f630346aa8c08a0f320cc2df401b8036004407d4e93a0f216fa6dfcdbf1ba2) (q (ReplayFast.packedGroup 6 0x1b8c7914361813607ec2228741050e42b204dc7410e161c4422281fb051e0a1c14681370d7a094c22787b70c6a01b4428809b0f7e47ec1b09051217e4424302956a86c3111412981fb0e820a1c147870b0d7a04dc14687110f6e18d41b0806d01361efc8fd844f10a2552c3718ef8813717cc2f792b904660b4443a809b0d1650aa43ac5f30bde1a2c8a84851a20a417c81090d9229a010c423cfbf01350d8635e8445026e07ec3a0828d050e0a3c388870b0f6e18d4129844f17021efc8fd83612ad244121b0c6bd088a04dc0fd8741051a0a1c14787110e161edc31a825317021efc8fd844f09ea0d8430282b904161f4cab290be86c31af4222813703f61d041468287051e17bc388870b0f6e18d41298b810f86209c2f9904520c641941b090610d4e1b8439a86868fa70ae43e947b7889e421483b9035214a42a4855860b008640b419a86a70f6e214435b4741889e04dc35e900d09161a7c88246e3825e211a09bc4df0dc61114333805104a607ec24280210032114c2278455004e169c3a0887520aa35ec8a38ec9051a4d2c830813702163c7a43ac6e3201a07ec09784450e821af4129844f051a0a1c147898510e904de01d82b72a4e1e2c3dc9245026e173c3e09084930b3aa47e18fd5248e3eba43acf091e3e3a5c77c8eff262a505c16893048e831b8c35e844504a607ec2278741025e21d4146828709ea3c2474b8ef91dfe505c036898490eb21d435e4741804e008408586bd09ea3baa371c6bd09161b8c2f985ef089e1a6488386870e82442a43ac4f51e35211e0108cf48d7b11447fa444588a23fd424285ef0bce1974222467988a2113c9304445889e40342458fe6845f08bc87e848b226108be2488487220507ee8e4844f08a2111433c81fb090a17bc2f384970946197443a9561045e000c38890f921ee1af442386311411211e2f985ef08a2113c640919f0d0e43d235ec6a704a6128c24b8451089e16042c3884721060a0482780350c124ecc19a86bc90eb113c22884450cf21c5c1174679a9de125c25684a321e118c63669208888b11442278445198653fc6428e728bbf137c8dc444583f611142a985df241228222efc4512ace111666184450bbe113c2288751045d177e50785f30bde4642222c5ef1986114473c8e6118fe17cc22a8d571cf615bc2d986871cee1a9c3188607088a19ec43a86790bbd355e661844f08a253fc0018e729987114463f84891c05282671d8a090afa27fa642c711045d32062d98d7498ff113c70041fb889e114464281fb1902122424b8c7f26a9320664281fb089e11446618c8126a9330e64281fb089e11446ab84a3198643ea642c44f08a232147fe9355998608ba8e4c451089e3f9c7fa848d1c0d4646343867b1ced3ff6228844f1ffa394c73084871cd53ff6228844f1ffa124c24f90ee9ffb114422790fd091a445a642c451089e355c6424e93883a3a4a7f6c4ed204d35c633d90069987114c22a85c30b4d1b8e2278d70841f12142f785e708a21b8c66190010cba1c4412980030e2e3ff47ff8ff51fa21a9c2518e03051a3eac19a820e99871b8c2448cc3202d3efe8c893b299871b8c244848d090a17bc2f380030e221c5c7039013202a3f54318865d04a60a341438faf1f86010c036836119864eca371c4850bde179c228844f1fe23f8c32e871104a6000c38b8fed1fde3f9c7e786a70c62125c70082871f7e01b41b0931d0f86209c37141fb83f6114422791c91c9e123c72851c98936122472f41fb894647220fcc1f903f61d926bac45108aa35d28d0c451089e196c05c84c69ae335c48d05331883610da985c8b10d7e26ca4fcd33113f21624288930b11d94cc62bd858311ce1444985c0b52a0526fe91689bea393114422784a9092e43b2054c60501510dd6020860b04d2472422f437386ea0dca97cc1311ab949a631e930a841f1824021820f0d7547fe03992f8a3e7045c049510180be44028a1c68f249a4d5498e5101806a06bc1378098a1831b64a234f65a1823d942ac8ffea183155c2aa8f6a9e5f430479785311e71430629a85331fd942862778ef2a1331b34693508b84d2434282ac5b10a3540b615c826924893e6e02b893f27ad3e3e74e854c9eab4f4c2a4488180e22202786c2d506f53b7612f812300c24eba768d35f24a500260dc855500121daa767c55523e61daa762c1b326f506861ae855303413aee0318033036a026275ac12f208d3a7602993ba8baf1a9c2eb4e9980a64f32711d33124d5366e0188125012d351633d8c129a8712949e74d0583721642410c51327951f4e31a82551702464409b47d1880a550a3dac073050602fa3d9c2b924891e462ff848b25291aee29886070d751b8e2aa86310dc5175e19b8c888bab36b413982671f4d0dfe1f4837e8ad304042849438899b102ca3d435f82fa48b41ca8da0842300fc304821081530ae41359408800f01c4023882080071c2cac28003000e0a1c7e64007800e1214ab7870f0e1602a4aa7910b2a9a39f2054c70b000e02a4117d5752af239a2054d5850e161c1cab78485000e000caba91010152094c9d68e13090a00dc251957722aa42b41b292170ef6419c8fd93b28153094c88a908b1cba43ec90b93ad20aa3c3401a83650f664eca001c70b000e3fc438587072ade5614003870f000602a412984850946) (ReplayFast.packedGroup 6 0x24b4a53948511c122463e385df10fe17bc4d085b325fa24821e8c1fb026e044c2ef87c7121a16ac01088330f3e14ac1e88891110e0ff40ef8d83028a283c45243d183f604dc08985df0f8e24342d5802110661e7c418917929aa083c4be852b12b216ac4c6896b28a6283c1e8814503bd00860fd8137004213fc2df49a18eaa4882486c8c7117a539c43d47c7a7a207ec09b820f03f604dc2ef8d750226008427f85150f8e2684486891b0ebe27fc6c789a8934307ec09b85df1aea008427f81130f8e16ec419879f117a239c3af8d8f119d24360fd81370bbe35d401084ff022614543e385bb10661e7c4189179131a24b4a4793d9121926366c183d107fa514c4be496587fa360a3e3c0030f8d1cfe3af873e91cf14ac93788e68bbf54fc2ef8020908f211c7dd49559b5220ca4a4d2af04d23602470c88b12aa5354481489f88464a022f3c40524f915e6390842519b10eee3af9426869310ac3a44113879651ca010c1fb026e083c010897d03f604dc2f785071ae100860fd81370a0e00842bc80278ebe0d22010c93b113e12142f785e708a2008400c844f004e3f947f9900711c23eb41128229016e0eeca8681130271238608a8a9900861fdc3c084f51dd204ac7028063241d227e49d800312ca2384188889e91c3034c0fd8137291224542d583fd03c21e748bf82f9131a480c47093d9137d24ee2298b2491db09ac12a826d1c5d2356818825f1c2d1fbe0fd81368f8f279c2c488e0874f114c22783a68d171d542d145f388a6113c07c84e48bdf17cc2f7854f0d0d15e6229844f23be13922a7c1fb041e04da22ac63500da1f1a107c0210d7a00ac345819b08aa36c46a0820f0ea215e446d89bb13b626844e2854f072a160c73c45798af2235446788ed07220fcc9bf8cb68d17350435e85f30bde00ac010842f0de21d441778749033a1a2c6bd8d91127625243f788c09cf716ac4ff4e798f4e1ea43cf87990a5606fc4898145082227b271dd51f2302354a3f7c7ef2a3d36460158021033a0c5446d89db02fe3db26bdc3b7299515e6010802b033627147b6445588a211542d986ef0af127160be817f13891fbe3d287ee8a9f48b42a78419137535063ac91d0915706247b6454fa45a1ffc4e2420f8ea2141c2a786bd00560084107887b113210ac177819d115635042c1889329be32da6bcc8310b81350621586f107660e1c1ee8c808a9f1af418c887b00561d446a0887f0a9e35e49f488a49a8336ac20893fa99031d64a2046bd8d7a26b62158c8c8d7b18c400186bd13ce27548d089448d7b1edc3188d750ea232046bd892113b635044d6879f10661af24d6c44f24de45a44d685350a661b3c88a4d7b8af635063a89016928b0c544a247b79a821d443db4d41885635026bac5ab0b52246a6abc5110a1a227a6a0c759295d34d63a885a28f2f360c0a487968a9f00ac00c844f08aa1b342a74cf58b0605fc82e4803900616e2661d227086d32b6136908a942b052c1af49ff8b76204c29549df8736081c18e92549393051c0df49b38a2225dea41841119a10d26a0c8411005603141a493fa929b1b3c3af94d0924f1b4c65648b182be26122a7d23502da153a406d26f101a14f21d3c0ef09c904de1d38137124e522409b892713be0e9ca24894c90a303bc66443a79162463c3af8d91116104de09b89b3142a0e9c4ef83f710a225dc0ef93b70f3925de227845512ed26ce09b8851132b1d4479e49778b5a152c4ff4137874e277c0ed81370d9e46ac4a6c30f12ed04de0158019026d23c618f8c8487ff3cbc79943a7874e2654a3983c905fe25321d3c3ff142a1d641d385e700325134062897704520f2c1d389b303b62144015801902da3ca410383c912990ffe3af83a7136603141c783cb07920ecc478894d249227221d3c3a7129a1d7c66143a7874e0efc12983ff0be617bc010875f24e252a41d88995049a10ac4e48a150d1208b433e8fc6874f0efc9e8825307fe076c2f7802b00420064478816f24e209341df83ff10a23cb4795839b04ca272479a94410e220e9a661c3bb018927b607781ea90a321446ce892690a327b44788145089e21440a385510da626ca642c6cf18ff102c1aa4a0f889e115436c854e9413123470449f988a6113c4f7c67501e213a24f6cd9d124e05144c289ff029a26cc1e2800313de4c2c05a81d2930b113c22a854a92c346940ef43a7863e0e9c1aa48758786084c1ab485193fe052447847d381fa07b23dbc7d30f6d211e70982591f991f4e00187d323720c64077889e8fa746848dc831901de0c5444147b78006179c00c89cf29a246843678227127626847dd820712c2512418b88988f6714442df4741906245b2371cd4f2ac51af635e8451089e16f42df84ff098a27e44f646bd93da16f233cc42f1a8111162ba817922cd0d86146822683f70d8400181fb29810d86a60851300061d742d1831112c908be2ad8f84841f0084013810b1a6907ee2898517113d04de31881748007000c0fd8495026e113c1078fe883f7113c09b84511fc504de0018489094211441078ff6813718143d94003889e3f9c22786bd013611140fd822f051e04dc1468679050e094c22884870086426c036956d00061c4489b8847226904de85f8487219d026e04d844503f61d0414690670d7a0d8404d81fb026e113c885914f0fa6)))) (q (q (ReplayFast.packedGroup 6 0xcc41978f28822f04240bc83f9022a104c217842d03de24a49b788ff0f4e1c8407f829f0eca0cc4769410987f20e3c08a81ff040607f41c1928f085e4dbc47f892901fe0a7c76f832f0af103561c781d101aa0c5c9ef88f701ae241408483f9002e00a40bc8125057a0acc1978333022e383c6f086cd02e9045e08a811703da1e9c14b8cbb19723bc4776876508261ca48d74297803e4ff2092c115003e07f40128da8821307f40ff838f052e069c08a801f004a0cd47d38dfb022e049476f8fad02124eb41688fab10d23eba6d4cdfb022e042c76f4da1884e100c8d74d9b83fe07f46c8cfa904aa3ef247bc92f01ae23da6c0c8b901ae230a1b7c31d06dd1f361c887cc8dfb1bf43a34d7987224f526bac6d9272d35c611c92069a8f351c0f74d5784fe34ea660c67519810f1e1e392429a8b0aa4a964ced8b5e1d742e44ce38b5200aa66ec7a50f6533660bb874a8df31bf437c85fa998f160c40b4caf882205a4a6e453da64614f20fdc2a123c20b9c8d681fb058d1d6e2d8875b08561d2a4b0c3f712c21dfa649c54d195e15225d4d17f22cd1d1e2d98746964b199ca9f4a0f883236840f74a058b621d2c0bb874c93ff462c91549f988361f52406c5ad029a20324f9c03504b20184972931c93cf0afc16183ee93cb16c434648ada31e22b2053c0af014e00b24edc25f2571275601e845c81b300dc24f80612a35013615d80d8800703340268002939f128c9e349c588161b3c8f249c3881e2dd439687310cd617ea0bbc63f0e62197c0bb41a38de2068a4dfc05d192511f603d847c9377197c32085fa9353017401891f293374024779811f1c21263627588651f5926162d485bc92fb147c2af443f880a10fa4a8d2b10b912516249940c8007000c8c4493b8006338a364c0030d91246e00192da922b000c66346c380061b0a489c00319b9239e0018cec8c5f000c3174571800615c246dc0032a6d1bae00186ea919f000c8ed48bd8006477206ec00301b922de00193489163000c93a48a5800648a20bbc00302ed17ee00185fa805b000c01648998c560184300826f006a226498e88a501320e549bc93ea914b180495f48998c5618041379256912716cc3778746911704bc67f488780ea4a9a441c05327050d860248360847704fc0e18047047521fe1c8926c90f70e649ad47ef8c7a0a1c69d47b797fe49646cd46bd80c24812345c67f0cf63062318c67f1a8917ce1cf8e3a8bdf015c49e93992701153eaae865c88a3000c06f949e81cf000c07392ec889f113c2288ba50b062e8a228c5890afe2ea2227cac7159615ec56441379c8604da0fdc0030c3254da09bcc5918ba15fc57f40198032382412f8fc4803309e41308dfc800707ec09b80190d7a000a1d3d4a722f648aa107c3ab273500862d5916c8007006400191a103f604dc10785a90c622514010420f841e20c40fd916d026d000e1078831000607ec09b8019074e245445889e70b5216fca618d56874f083c418879d004207ec09b85ab07ee07842df80d309fe24ea107c021276e083c00c802123420c544a8420f800627ca0edd47f10e1008601081db003202d4228844f0a2a1312010c0210006273a0edc1db0042006410787b713c9083e0fd81370042076c10789d50b5200ac44c420f916200620edc1fb026e00842a78913113216ac01089e5005714442df9367106100663f781db041e006445e8589119e246a00cc20f0032482401583190bdd00ae1d3887b0b12229200cc6cf005600643188173297d17be107802111b6162431889d4841f17bc010820f13ca0e9c44c85110b8220c48bc85f30d1646322f9c021041e10944f245ef874e17bc1078319116d17be47383a703b621fc43d85ef06060c3c18a888b110e220c2f993530b82224ca128830921b1f9c47ac7e1118d23c69db8d7891cf106c47345f389fe17ca473c5111219233e0158019130a482436c816c918316ac2de92270efd076e01081db00560064318816f1182236c4ea81490b123cca460c1db00560064318816f041e0e9c46088cf11ce0c6443d48e788360fdc2d58d8d22da20cc41d879f0fd223c43bf48cf91ea162450248c187ee18c410783a7118222dc47a8a051b061e7c41988c78a221702460c1db00560064318816f0b560e9c2de883310761e7c3f488e70efe0e3c478887b119e53b418986cf06ae231c10988c091e30e3c1fb8d83073226a447889c292d73bf4419495987e60e7c21b492d8292545a486c9590b810e9e00183a70fdd240e2d88746874f00841d389cf0042083c4f2890d10c50e9e1d3820f13e6218c2d594c312290e9e3188903106245e490083a69207240c8b643a7841e18c450288f510661e7c418917913f20e9c4c6892c92b351b441849218a0e19eca87490d8c62240e6ba83a78a2a0e9a3bfc3f726611a2e010867b13c9114e2769008804f09bc3bf4021804e27e401040278042114c227802701f219d4274402783f6009c01081372a72218c34588b691c310943ff87c78b06537a1e8c75f0b45009e013875f07a1009e0fd8137004e083c3e38903133622462d588628f8f009c0fd8137041e07ec09b842101fe07c48bf88310a2216fc69c85ab1259177e21491b487a35134010c1fb026e177c01093d11ae900862ef83d103f604dc08987c7121a10140108831106645fc8bc879f1122) (ReplayFast.packedGroup 6 0x1c0c2098729053e50544d3429f8b520a7c466892d1209207e014899d0ebe4f44a0c89c124de4e1c48446918e06104c3d381f1085210ac2fa85f103fe1a44a1147d783364a7446447bd8d661d7c38183db0e5d0a7e18e83f90e420a7c9d587d70f4e1e749379419245a22e2394c703084e255c4ad896711f649bc3ce917f245a506446147038402080c20283ef164a014233cc2b91a0d10061008203080254049ca83ee8cb719d420795008bf323340a688b88be7051c48b45e9873e45c22eac5d51b5a3f1412c8fb08af307fc101930e8a334a848ec4481879a0e06059946886df07fc00b801f03fa4bd4149435387e617ca1a8c6dd06dd0cbe0a4814b12090bde0bf8a0e81731d7405c81738822520c66785cc817305cc3ae8017005202e40b6832f06a20d4c471814705ee12041c089d089031d74202928328ba51044a08a0113820e0e1d0924887030cbc471875d0a2e0fec2e285af0be627d217bc2f711423a6c06b85a312cd0d4e1fd875d029a0d4c1c183811e650e0e17b814d003e009443b926f0f3a45fc08583830202103c6c08e908703360c2bf879d22fe0e021c1c2010406040465f8cb52a450e063ae942928ba229c9558a0a86a71d741a983810b1615fca1485cd0a3227a21c0c3530eba50a42e688e90a3215f446e4353829a3cca1a8c0b9117200a400b816d02e61d741a8891702963ccc2bf942912390bf626d855085ef005c01285a301f502e605c82fd07720bda17ed45d0eba50a417e83cd07960d4c4eb8315128d0d4e3ae942928ba17c42fc87030052007c0d291d905e33d947fa90150ab63d9a08bcf711ede415a06ac17923ad02e61c78117066605cc3ae85f103fe080400f8203285251742e48c8d0b3e0fbc8ec840f05e251a405c82fd070603540e1887d114e226c197846f1142053479842fd8be2005c00f80290bf2069438181cd25d605d2178c01f004a042c2fa85f103fe080434382f105f90cce3ae94a0822f0e3c3ae85f1002e007c01483db285e1cc40ba8ced0b9a07340e981a507021c7c26093390166168c1ed875d2882517439786b3022e225400f802502161d742fa85f103fe1a1c17585a3296905ce199838f0eba50a4a2e85cd136a05cc96c86cd09b655220b9c5cd297a05cc2128017005205d40e6817903de1eb40cec87128a505ce00b801f005223340ce817325310cce00f80290666233467689ab033a05fc1a88ccd134d0d463ae801700521b34a69816d12a10d36366918686671d742f8801f005217e4a14945d13560bdc4da83b9133a1c0c0d286dd03123daa197c75d25b21b342a8854d09b64aca17bc75d1fc10a5e15b82b284630fec6c641e383c60e541c888d683c723341cc899e82df005c014820303fa0d4c1a886d302dd049628985cc81ab04540ff8017003e080c0fe802501aa08c42bc81170d66078c1998383052e24ec1ab80fb03863a8c09280bc852f0ccc1978957052e0bdc4bf4333865e045c359857903fa109ca88865a865f045400f8025021615e408b832f040207fc21682e6865f07f408a936f02023b8c19a8ede83c715e4a348230822f15e411881ff03fa0a44118857903c607fc08b83890e0e0a4a08bc117022a005c00f80bd034e0d7406a82310af20cbc21683db04a617c410181fd038606541a88481069a17a47518e9b1d4a3a7c19987bc8bd3005c012916b01f50d3608a936f03fe07f47de8fa71dc20d3479541178af2045c118434d866617a2197c1e30af208c406a811503fe005c1008203004a0d741c28383060203ec64c83ef1d4607f474f8253002e1c1c75494b91d560cbc74d834d03864a5a197c333247606e440f4301840608040ea841107dd078e2bc80d5022a005c100801f040607f40128eaf1a4a3f747db80fb060224ec19783ef03c63ce4199865b92ae0c344cf432f83fe3f24216936f065e3bc22f4c0ff12fd15e61db8230865f52d416989828567255c461814711f508c608a80d504620acc49783b306262572159c92f0566366c00b802501f624bc0ff801f03fa353c1808d5d12ba46641ce8956846303541008203061208c464c830d1272109c20283ee8463045400b802501f60c24118830183aa3682159c1ff03fa3a7c75082571d4508c6186893881ab034c18b80d5237223da06ac2b3022a4dbc11880d5076e3b8c07f80d727be23fa159c42d052f04546dc4231862e24bc1db80d5022a08c44a9936f1aa108c60fe80d51f5200ec0ff8fbd1a1a0c5c49785f10bd217e4101835d05a210b441c8913070a08c43df91fb041a49147ec86090e523f72118d2c904623f44315812326063f5c25c8dfe81ab0c5c06a892f052e0e3c10181ff085a0e143788d1512f10a5e06a895301fe04549b78cb9060225742138405235d04961c781178cb60a4a084c2bb056e3eca06ac0d5071e042408080d7022a007c08b8d1b235d045e2058411080a24146c0839f121d042618b80d3022a07fc00b801f03fa0f6c216936f02120a441499237098202f2084c0d303d223da06ac0d7071e07fc10193df01aa042494782f711fd042618b88f7040607f40848351038651a2084c0d703fe0f6c6b38679125103569ef80d7071e07fc101811503fa241406a810902f2070c08b83850db6049414b86f112510a5e0ff82010e4210940f787a70f5a21c439e8677275623fc14b82f0824b)) (q (ReplayFast.packedGroup 6 0x125480a40cb9d62180431a806d04aa34ac47f8e11006a241434781f506f63bcc168812d019a043403b8f6b2286032c04c4905806a18043bc87b1012e0c4492248ff8c0209549b088fb8d1e4aa44b88ef28417082c1acc6a32035082e12a84ef1de601bc1ac8eb1255204ac3d887ed15323fbc25f84e126e64084147860501360ae47ef803f04163cec19a854720550d6627690270d46406c31b82550d424084817865f0e220d6481587b1278104be31a8255026204bc7588ef3056e00ec3e048f789da13d4804812f1de506860d08f3b271a40520d0c63500da08ec3df87fb263a0684935482b9ffe0954415828f202a23a62ba8f65173920ae7b582551fbe20ac3df88e7a39a2a62471c12911031af492f888091bb4c5c7b547b78f6e009c75880031e7523460db81b11e76000c7b548cd88221cca464c3472739230e251930c917304f41b181ab031522de02493a6916711041448f8e915b14ac4098cc687db10b4a7a83ec914f063445b4327995a3eb20fdc42d07ba0c9419380dd03f50fb621682a105ce091420783ed01ba075c95143ed881e10b415083ed114348340fd489baab649ba44ac5b30dde1d44218874a8be30fdc3f187e522fe1e7c8b381ad03bd02e605c85a90b5617c458b94c3149917c621a85f08cf319e4028488d8af625f21bfc3e306fd22260309310910b0e5498c488180c2276a43ec047110121de20590c090d30a0c8ff4339838a3a62108c339042120f61f288e683471d5c0d143618c260d82152c66d054920e625b932e81970954065481f84562e323ebc03b19491f1e1378c7c8be317c4208841901721b348d594810f8e1f8c2fa8959061e29145b3816b13d91f1e2f886cd235610443489471061e2dca280c5010e5316342e045f18b561b348d585f08df316cc37c874a8e070c3c587467d8f8e547a227d22509c2152205cc0b90b560c641888b130e062da205cc0b90b524f442278111174e16cc202842b0e51113e2d493d10a2219f40d385b51746113c2e0883122fe4bf23a9c6cd10791ca63aa8cd913411c0e8d5867501f233f49e982ca8d231d44a17467d8b5219f43488111174d1a462d485ab162e14443a889768d13057c67e467d8b561b349e891ab0cfa52042f8467da7a21b348d585f595860c3c55e45f1961e0c3c58945d588561d64177457988364f144ac450d9a6224f44934483998616f2219ccf31061109e3a98a048827103c33a9444804b196c012429f88620fba012c29f12ba009418a892e8337066c6a94025853e00944ae4401807648fc9224381863a49fa16ac20105aa080e32d802504050b5600f82d50862196c20942d585aa17d42f881ff0d0e27842198d7305d50b56217842d13c20e9c4c14203861e24ba100c1ff03fa0b5410081ff03fa1c5c925420183fe07f46cd826904ba3e9a00fc75f080a0804101801f1a5a0fba00fc1ff03fa007c16acfcd04aa3eea00fd43f0bea17c42158689084e07fc7e6902905aa007c01489811266509c3eb436f87021d7c05c836f116610142fa85f10402080c69683ef08522224344867d20510dbe202842b0eaa34b48d7433d99ba33e205cc1150702045405c830108520dbc18b893302260cf21b7c0b906020454214936f0bea17c421586890a1902e605c829f0852100205cc0b9022a120c4c888ad08421d541b74483887e10ac21384830bea17c4344811526de14360ff80ff1dc20b54777448383fe266447f89810b561444749921d02fa0dac1b188c907963ef222fd5070e610e0632d869086eb10b41c640b9899a02e21b7cd3914210cbe2ea87170dc50ace20c8d46852f1e7c41985f2852b19fc7ed42938a3e20320f1c3a91ae107760ff820108264cfc174419b8fc645fc8bc872882df0e6466b40fb9ada40ba012c29f004a0f341c08690804b094c0ff8017003e00a40fe8025103e05bc1b780fb078605b40cd81e30e1a1c5c14a80bd090a077479c8f351e523cec74d860909064f020eec2b3061a21dc446814710f9066e014801702da07f47dd8f3d052e3aca0b7c81f04a607fc00b802903fa04540b7816d03363eec7e68f3d05660cbc01f82b7057214bc759902309be13848058ff10c1603641ba845f1c263f843f6828f02561a3c80e89711de9066e40f816f03fe07f40cd8293052a0edc05b81dc833715e40cd41e38e221c4c14941dd853e02e40ee830f0a19066e14f81e30052005c0b6801f03fa1c5c388819b1e5a4a647d48fdd067223322bcc29f076e0a4c3858579082505be40f83c3081605ba084c1090f7a3ab2286c8c30e0614344b9481fa9860a7c34847bd85760ae474f450d92b6258c936858d0a1a54f2394d1bd22e652922fcce7d1f4206a47ad413589fe04d20eec3f307ea255a06bc0d703b917ce2c48984865f0cbc2fc88e2865f0cbc2f989a68d231a4418c830f11091a4644a831112b9078e0f186908e072574461839912b51a464ce89b9073e2342209c41312a60c3c4c1441385f20c0c4ae429f8e060a7c1ed820303fa0efca4b429f853e1c0c215842913320be44bc433d87920dba14fc7bd0e0610a414f89530226109c214898112fe23240be833d0f4e475a19ec427085226041ca831d07f21f2419e8145028e52fc47f429f8d221e7c3818427103e1d7ca0c80b90f3e00a43af93d1270e0a7c4d7892324de27ea14fc79f0e42) (q (ReplayFast.packedGroup 6 0x2a4063877b20561e1c2a384bb201242840ff80031d6237349df40a98c1200d464d833504de4f6a04bc2d30152121400084dd09b640547589021012e3ee41398cab034e06c42c88f6a812f099404b8fca84cb02a424280010c56099c13283eb0ef61de48fd924d08c20dec25784dd09b640547ff8eb120424c5c1068f6b06723ee21bdc0a908c20fac3bc868f06f60b4413280850002015401d8fb9068a21948b7946112e205d49ee93271de50fae1f5860180763ee22c8c13f00aa118426e886124650fae054848511123ac40008265068a13e4065427b993a4052132c0a9090a3f7c13d864d010a00042c88eb104ca3f2c14c862b113222247dc838b27a60faa132c0a9090a09947ff8063192e025c7dc459184ca16422fec8230195025e13c82651ffe018c31480a9090a0004694861f0d32409c2c88eb10062048c34f809720420e2c46d884526ba40ac36b86ad0d5611644f3874505c21a322c8c0850152193426e84c887d721149ae902a84fb000c75842658c0202a20c2c08124b902a6054838f0c9a00042a3871c815309940008547205617f47ef80a91f7207f49e582710a5e0a2413e90151c223f2c25693eb0d3220fc4218845204e1a3c8f8838b12e222247798eb127e6000c4688f650b2102a67ef803b1f960fac1418e11006a1af4000901513123dac02f81b1192e02a40c246bd87d61a741418e11093203621f5c03b1f961af470883eb04ca000480a870513123daa1f5c1a707d60ee49788ffe8e0b12b40d88ac48d7b0004434869d80763f2a132c00104a609947ef82711f7209cc12d8e1110d23f2a138c61f1d390996129800100aa09ec13882651c223ee47e588b70c3e4f2c0b282268803479c7e5428b8d3a4022105c4411fbd0006000901b0413032c26d82d283431a7c80d40d9a3ce3ffa065c69f204100ce80d88870c820362000cf3b00023bcc0658fff096208d47088033023a4ee47e5803b04be3ee402b8853279601fc2978f6b035204f464f896d1fbe1dec145878d26424a4a065c0011de63cec0d0900909ba3ac401c804d81963f2c26e8eb10192046425d861109b64084026878b0f7213d481392ff04a60a041068fb88197137475884bb0c2218d426d902105761f0412980ca8343000485040cba5fe13d481340019e76000403b806f00f601e47b58e111ffe3f2c019825f019500060009014825f1a54810400190a63ffc0008fb9025e384469493c31f96097c79d81b70066018410487f9092e3dac2a980990ef21a3c53692fb259104be02b828d097e33fc11a8fff097e184447b92ff204d000679d803b1f96000480484dd275a12ec7588fff202a04bc70882870096222a097c2b7007e09ac09181b700c6328c049902b0ef647ec63687151fbd000680a8f3b00763f2c000812f03423844143804b017d0686042826b025212a40db8a4b144a0a140e9412f9e76000425f84b11c223ffc1358129036e2514276877b204e47ec7ba82e3050a45947ef8a1d05f231b2000d0150002384414382351eea3fb47ff4001822a13fc01f808504d612a40db813b000213843bd902123f6026a065c2092029019e09e878e807700ec7ff80cb1c22019c7f7823520360b4c0658e1100763ffc0338fef046a04ba033c06703424022033c0671de6032c708803b1ffe1a6c81393f309720d620d0c0671de6032c708803b1ffe4eb4097c8392036036634c902680cf032c708804300763ffc03a806720121a8c979901a80cf032c70880d91d62019c01d8fff04aa20e481392b90f7e47ec04d84df204103663058255056e046406484008197032c7f7812d0342406c0658fef0c1600d4030803b1ffe09543eb8eb1025e3bcc9d6900902520362097c11d025d06860658fef00763ffc34f81a10d3240841688217204d032e030803b1ffe0954065901b04164ae44b890271de64fcc300c4af05a71a8c804420b806a1efc8fd87050136061675884e12041032e01a806100763ffc12a84b10196061477982d3137e1dec3bc91fb0d1e026c11990210b9e13849d28eb0830b00ec7ff93ad27e640244719026819700ec7ff80cb1de64eb480484a92029032e01d8fff096218ec0428255040a08ac07e811d202a12a480484dd01963ac40998291056e4ce41658a44825f0954305812f0136061481041a180c20954252837b0d1e24120c2c4df01b24022097c7b9071626fc096c4a32029032e01d8fff275a12d431d823509ba04cc38b851b285211ea01dc0cb0076384424b90148077032c01d8fef021b122480a403b819600ec097810c8077032c01d810da012123c80a403b8c6a01b412a820509b613748108eb10f7a083401d87c10f624fdc77940cb819618d40368255040a0434708820b201204bc260812d1fde136c26e902105963ac43de820d14ba1ec43478305046504b6065810d1c22082c80484c1025e11b412a882b03423f7c14781c701850436065863500da00d40969009021a3ac43eb81231dba181444082d120424c54813412d806a032c31a806d04aa13b409490270d7a18dc3bd877923f61a3c04d823320420b44969410d84aa13747f7810d0fda2a62086c63500da1a3c1198b8105a2061477940cb80da406c300810d025a384435187d701964022096d01b021a09541059009025a1a7c81084db11f23fba086c10d203504b680d80cb021b) (ReplayFast.packedGroup 6 0xdc019804d0f8a0e2c13d404d804e3f2c0008fef006e013402e87f6809b009c7e5826300c200047f7803700be173c3018233009a408202fc00108b63fba02ec78104f5013616880271f964c546af4033800204b47f7402780023fbc01382871c2204b40008fef004e0a1c7088037050a3f7c1408fb904a600cc3bd91fb2766026a019c0331e7600047f78027050e384401b82851fbe0a047dc825303fe26fc8808ef31ed6000c47c8eb0806700047f78027050e384401b82851fbe0a047dc8253036a01f43dc838b06ca3bcc0198fff275a4024063849f0f8d00ce2468eba804f04347dc805d00be013470880011fde00cc79d811d04d63bcc9d68fff091a018c013837d01b23f7a086c05d009a38446948123023a3ac4779804f00f24e0a03ec26f18f1017603e804d1c2200047f780331e7601040868ef300ba047c3fb8781025a025208fc10d00fa013470880331e7618f40008fef030e408499c811f090a3f7c0e987c704ea28647dc86270265061e0268e1100663cec0008fef0c064f8480a412f81024e0a086c05f00fa013470880011fde00cc79d8041275a3ffc2468063012a1dec8e6898b0135017e03e804d1c2200047f780331e7634a4804849f018e017c7ef87c71f7209d409780792706013c09d810c825f402402680c700be3f7c7088275006601f409c810d83a62862063d0090252384202fc04d1c2248547b5805f00023fbc24f807d00663cec02080950ef647344c580d880fb013470880331e7606d40d48fdf242a3daa026c0011fde00cc79d80410c7a34a49c88fb9009a3ac403e8ef3018e3bcc758900900023fbc15b95270f121fc45ff849b2029031e26093392042031c7ff88390d2a409a063c0011fde043442b407d80e618f47ba902700fa40242609339025d01f62768186809b00047f78d2927223ee430580731a7a18f469d842d06ba00cc79d8045018e01347ba82db025618bc9bb934b01763ffc242818d202a3dac035807c818f1304963404d9de601cc804804d018e061e9798ffe818f3dac03280011fde34a49c88fb90c1618f469d835d00663cec2368487202a01f67b29196809b01140008fef1a524e447dc863d1a7601cc0198f3b242a3f7c9a08fff090e4054134938c806700cc2a9804d1c2249cc80a89871ec90136063900900023fbc6948085006e127c0268f6b00be01f47dc93bd11064f4c7ef8079205606bc4cd86072752025203ec04d1ed6031c804807d015302a47ef407d80023fbc305849f006e4ea4880404d8066154c31e807d009a47647ff404d9a5201f44418fb9242a3f7c13a80011fde031c804849f010a07fc23680630f6e3bcc262804c818f00cc0008fef030e384406384b5202a3ffc7b28063242a3f7c13a88c30135031e80a81871c2200047f780330aa624c47ff848d0c7a4ce481081ff1a523d9490a807d1fbe220c063827503763ee47798cab04f9061e0198553098249cc80a80071ec9047e0008fef0e2a40544d2902a81b31c548154033806602a638b902e809b402408f80fd00023fbc24f80850272292a019c0a91de601340198e11018f3f7c13a80d90c7a4ce481080011fde123401b89bf0ef647ecaa584f51f724fc481340a9809a00cc7088fdf0c7a00047f78d2900f23dd4441902704ea3ee40549009275a4ce47ff9021091a018c316954b249e11c2054cf75204e13b406c404d806638447ef8d29090a01347ff8081202a220c13a8fb900023fbc0c3809ba0560266388902e809b00cc7088063090a00047f78d29009a01e47ba8883204e3ee4316847111ce1fea026cef3006638442428fdf202a00047f78037023a09d44e7877b0ef2473492682b5069d00ce0ff8073008e34f40198007027e21f426084b9005a041480490a11ffd00ce0398d3d0c7a34ec2168d2927223ee40238fdf03fe00047f7939b070e0c940168033090a130425c90091ffe13bc77980cd1d6209a447c4033808e07fc039863d1a760c940168d3d1a524e447dc901500023fbc9a5810503f6036423684890aea2e74617820717b90006694800100aa013470880331ffe082480d8611097e40542a3902b01323f2c31e9391194221a40398287049a34ec7dc90091fbe0304003820f2a4a0cd42478f65185d026601980010412406c80a804d1c2212fc04c80071eca15d47b5803b1f724ef47ef825d103d0266104901b009a384404bc28d0c0101fe94a8ffe8067013470882350065013604b901b01323dac0268fff00fe214a026c001012e406c0268fb9277a3f7c694805501323dac6478fcb04c604fc80a81bb03fa125c04d8ef300ee000c758803127f21fe43bc85530d1e4b241ae81a4813701347dc8097203634a4000805501323dac6478fcb202a125c9de8fdf04c606ec0fa811d280e1f1204cc001012e406c80a804d1f724ef47ef81bb010a05e40e880991ffe15d47b282151f960a0413a8ac88133000404b901b009a3ee49de808502f2074480a8fdf0376184402a84b110a64ee42a3846b003a3f2c815852f04c60e94196886522de05b2026c097203601347ff93b90d39013613580972036405424b8063006a00ec7e580a91ed606c404c877b0ef247ec92693170c5a409c04d8ef309de0134804409b85c64c5404d9020815300ec7e581ff0002025c80d9015006a021402a813f242a01f47ef802d1936)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18dc6b4418383ea195432981af173e18e431e863703fa2e8428393d1173616a42df883122fe45e4a538b79243a475c8de817906d603f48d8818283eb194c32a86390c6e07ec5c881f5174207f63ac834883eb195432981fb17221d7c31e863703e907ee32a865303f603ee07d8ba083f7195432986390c7a18dc31d841b0cf6463484990b7214e21c42aa87ad088a2e720fac67b217107763ab8902835f194c32a86390c7a18dc31d875d12062e842d18b6b0cf60c3c5c887d1035e1c5487490c920fa436c17c855508a906be3ae8903174213345c3830f172210149e8867b071e0be45bc842929625234562813f02e20e547af8f511e8a3d6c2aa8e228343480433d8507109103ee31c863d0c6e1d443a4921107b6061c397871501f5061e32986551716060c18a8c3a8307194c32a8b8b0c6e18f40c185df05fe2ff20c1c6530ebe2f1c32a8b8b1b1e307ca0e93e482ef0dac62285590ab6431209fc13f02ee2ad40a68b0282ef051c0a58b54827f2ce45758149185904f63539344825704ac6ae4133851a3ad2019c27f116d005e00b8032825b005c37c4003802e000a053c017014d047e00b89ba821b005c0bb40e7802e270a06ec017084d036600b80e68197005c22840c7802e1b22054c0170d5d026e00b891a8133005c48a4097802e1b0a03fc0171a3101f600b857080d3005c3754067802e233a032c017117900fe00b88a4805b005c2fd4029802e00b2012c0692595005e1008016803f14d401f8066802f019400f8203004a07f432d895d0cf2235c487801700520b548d7840b02da267c0ee814713290096012848106dd019616a8300804b009400f8938804b0c3c01240619c3e018485782591cfd0186139825b1c61017e197884680bb1044348404d8d9a0d9a021c3c5138901061f3859f0e9900ee856906704b239f201bd17922fe07bca33873680671d7c202891a804f1c8439186e4801f04f4032800e8003009c80d80011fde00cc250901480674054013901b0d32409c06580270002010401984c700763f2c321808123b23fbc7088037009a085c0c182e305c216cc779874b137e1dec8e689a50e4a40aa01dc0011fde0134013901b0bfe4fac0208e1100023fbc013901b202a00ec7dc81fd00c2013441f88450d1e0e2c4b88d4311123bcc4688eb0808301340198027203600047f780431f9600ec7dc8041201212dc80a8fff00ba2164639820b205501760198041201212dc7ff80272036010c7e5862b009a00047f7883f00ba23ec01e8eb0808700cc013901b008618a47ff84b705a5010e02680011fde009c80d85ff00861a643519027201220e403f805d80023fbc013901b0bfe21048e6845d0a5e20fc926804d006612dc80a8fff1da22ec498b902b1e763dac0e1823b027e1eec7dc404380023fbc013901b007a3ac40218fb904fe17f2026c05d1c22009c80d805f009a408404b8fcb00e601f48138253004e406c694861900925264113919d04960afc13b86491fbe3ffc19f837309ea332c16f8ef2812f009c130901a80fb094c013901b1a5209e4130826d04ee38447e58fb91fbe0124125824e809b094c013901b00023fbc13c826104da09dc7088fcb1f723f7c0268eb110ae1a547798f75204d0136220902b00e600cc013901b1a520d0c1279027009a3ffc25b828a809b009c80d862500023fbc276900925f240540d381c70a624dec7b5403380663844026805d804e09e480d404d809a21141c5883f0d1e01747ff80011fde00cc7088037004e406c4df8ef327e60d6c81386491e1a3f2a02ec0011fde00cc7088037004e406c3c88841239a20da026c0011fde009c80d85ff252a19447ff8027203618ac200403380ba009c80d804d1ffe18a40198fcb00023fbc80a807d04fe0a0c7dc8fdf271a1e4479d8841107e08ec92688dc80fb405402e8027203601347ff862900023fbc4748007059e3cea02ec0272036017402fc26d1f710176129804d00663f2c013901b0002012413b8fdf202a11049c988691eca1544797857518c501362008033804e406c13080011fde009c80d80331de617fc4b8868f107e4faa019c0332042009c80d80011fde00ec7dc80412012012444582891fbe137c758803d106e47344208c7320290106013835880670684013c0271f96180480a80331c2201349ba8fff126a07f402e80271f9600047f780411e764ef49e980972056154c2ba86070a6249ac038813f10fa1fec06e91cd0151010604c80410c6e409c0198e1126ea3ffc02e80011fde14cc0138fcb0c6a4df47b5805f1fbe01c40a2893506c2101c81583550c0e0c8418f93ed2389017e0198e11009a4dd47ff8049272613042294041806638441b0832d00ba00047f78041277a110479d902b1e5e262c2e887f28083017c03e80331c2201349ba8fff126a07f402e80271f9600047f78fdf0082154c2ba926b0ff61ff48e691f101363cec9e9813f10fa40ac06e86070a6202a64ea8eb0813714cc68240419fbe00cc70884c1201201740008fef012e3cec02081b9013240ac28391c2812f3f7c0138fcb0066384402693751ffe18d402e80011fde4f4c81585311d8a261c7b5407d80663844260900926ea3ffc03790a080bf01349f7405d806638440008fef090a405424493011ffd01360198e11004e025c7e540338152009c7e580011fde) (ReplayFast.packedGroup 6 0x6fe0bf81be849b141c12641c1883624344ac41bf838206fa116c509114507ee28385c083eb46ac18788fc837f1124226855f10321e6c3d78285037e24649e88910837f07b40df89d32912040445141bf83da06fc9e8820e837f0404101934d028a06fc1c78a6882670eb409941c183461134225828502fe07ec40c87730f5e08b40f783d7104a16a4509892513ba1d54a44918f115d068e0fa828b0346093c1a781c1056a0bf412a844908960d244f8892b0806513c45a8101194e10e44e5817f076223ca1a4c28b03820d2415a428b849e0d3c17e825503ea15f4a5189f08347068c0fac28b056a093ca558a0c8347093c0d1835903ea0d740bf88f286bb0ad412781a306b207d40c494b3139507d617e85ad056a111c22684490abe204440481f50a710d66a5582b483470ad417e82550afa15fc4f888df2976068c4d1941f13790d2691183490eb50d3e3b182b483830ad43b181c0869319dc36d8348865f113422587210fb90bf617e82b5856a093c19742fda7a20bf21a4c44d0892112c27b88150ab90bf612794ab1405093e12782b504aa0bf44e6424f8ec6173427f84490896093a1a1d48911450a0e21082828673529427891bc85fb11242258503049d0a2e19c82fd0b5e109415a85c709fe145c1454339856a0bf4197d45d13c50a2e145889685fb16bc17e430186d64a9217ec7610b910b56033802908d2152a169c6d923550ad619982b4859f062465b84430abd0afe40a8562856f1d742d1424d8892112c12642b584aa0adc44e850b05690ade224844b056e517445a850304990ade28782b588320a2e080826285134e7c29d4287809601d405e428583f6110ca8f419d8e421134225819c8507040c13142818d66203213fc6b30a7109f620d827ba8a62014132c449089619ec97040dd88220372131c449089647ac0f842558eba0492116c4250ffe15fc116424d849a4802127d46f049b19eca1d424b91b2274ca4089108477113422585990f5e07ba11ac17f046719ec6b7422d8f521dcc0fd4217816e020a10ac86b28dd083e8eb81ef0832278a08dc44d089616643d787a303e2046c0f0420b8eae0492104c0b5039d06763ed819c8407225ca6189108403202c41241fb889a11240bf855e83eb1acc3e841c189fe1732045c08b074207020d7c53f0b2a15020cdc645110d061e1b589f282ef10b411c82e903360fa41c78d1482670c7c63f40fb889611343ec40c1885a532204ec6cd2aaa1524271852300db19a401640479faa0d8c7b3403d872a0c748dd402f877e4f440b840098c720002003c007013a1c4438b80fb0ca6195431c863d0c6e18ec017831506160bfc004907720fe3d0483e85350d361a5483a907b05fa313c60785df17b5002617f8315007a09a413a806d008e38d40048de280db429c8548f430d361a542eb909b214a136c84240478aaa05dc0238f3f001240f2023c361126a012420380c106aa0f8c8da9175180900f685590b721023d1c85d869b0d2a0bfc13a82690a6a427c8108e37007a40fa017c0070e221c5c07d86530c7218f431b802f05fe097c12e82551c963d3c86f90e921d6413429a869b0d2a435c810803d8266136c1758551181d00be04e806d000e1c4438b80fb0ca6195431c863d0c6e18ec2f0803d04be09540178f4b1c82436c82290dd0d361a541b086a7219e43641968c8909b642fa017c2ff25861fec8e6802f1c8e39246f2869b0d2a262c71f8e4509b633a2017c55502ee00bc873904b0d36435409984f51e0500be96187fb239a00bc06081a70ed614bc29a853108d63d22017c02f24a6011a0bbc06f00e20bac2ba8c10808f01240259040807b097407d40098a6a0cdc004400781f600f412e81f5013a00f4388871701f6195431e8637000e01b412f82551c82391c72488d525861a6c34a86a7035e1fec71f8e45065a213c26d86bb19d1001e0fa803d013a1c5c07d86530caa18e431e86370c76001c1c48575030e05dc1168dc31f0e155434d80471f0507d601e809d0e2e03ec32986550c7218f431b863b04ba437c87482ff04be1a6c72590d7000e011c2ab8f88807b027438b80fb0ca6195431c863d0c6e18ec01e90ab216e420434d82ff04ea427c71b8047000e155c7c0403d813a1c4438b80fb0ca6195431c863d0c6e18ec2f08623040200f40038389030e0d8c17f8f7f1ef61a6c2aa80471ef100f60fa82751c5a38d42aa82690d361a5470a8e2b1c62014c26d882303f633a46e08607007a4db41cd8ece840341dc83f907d05fe155434d869520ea41ec0238e2525ae1fec26d91cd134a33a2023c007008e15d444582eb182107d683e90b7214e42d40fa8e3300c606ec3b5852f0a624f2c84441ff83fe390412c904483ff095c1318e1a83fb40d4137907683f714bc298846b1c4d07d683e8e3304de40ea0d7c0532525027631e863b1f82027431d80fb0e2e098c7e8409d8c76380c388871701f6195431c863d0c6e18ec0d79073212a423c849909704d21a9c34d869520664234848836109b6208c1969083013a3ada0d7c25d04aa432486290cb219a410c34d86950d4e0d8486190c7065a136c41190bd1d7a027630385310d7602744ea41a19c7a097471441839ff6155480840fb8ca6195407d86550ca606bc5cf8183172219340fa87110cf6141c0d0950f0cce16ac4668b1483eb)) (q (ReplayFast.packedGroup 6 0x21c4a3b86db0b321ebc3ee87e30efe092c10791bd071e264c0bc836301fa271c3fa939b12960e744d8424b834606744ee807f1426106c390844d08961f6c2cc88710f5e54648c6419d834606749e889fc833b038c0d1819d11de16b403f8a130e42109411d817d04c9067607185ad0346092c3ce926f1362068c03f8a132936264c21181a300fe0674509424b834601fc1978a1280ff068c12589dd0856098c4fe807f140e09ec2bf8c8d11dd09ee0d1824b13ba101413189fd01c611346d88c71050226c2125c1a30832098c4fe80e30ea236c44d8926f0f3a45fc0f7922b0496264a131c1a327a22774348840f06b1095620287550e5d01fe3a886ef0b661d2c1ed872f034601fc4fe80e30dde16cc3a5842b13ba48bc4e386b31af21b3c4d8407f8dde16cc3a583db285d01063a6804107b601fc2d386610e6109363388732849710c40bc81a305de281c0c489c70de235ec18a894a81c7038c0d18925298622bc8c787510496284a0c5c795031507ae20680ed03d507d628a928482bf1b348d5835881c7038c0fa85a912324f44488828901c607d42d489190d9a057c2db86910ea20f741ed92df25b2487c1418669120201f404c953283eb038c0fa86770cf619fc495890101c6057c672891f0af624649e887511b622444a99929f120e1b6c3e6890a83eb141c0fa415182a2162412a415191ca160c4fb40e381c60544125c42504f50546071824b02be05441a18263049a0cd21a1c8a30b1221e219ac9d30b122362131d44908221d7ca16928304c616244b4894305e6263a131c8cb118a0bcc45f415182a2530c089889682a30934071c24b02be0cd450185890b0e15ec47989f1141a038c13191b9088e11242888ff309ba3f8a071c475297e46e40a880e285fb1d44449864105f90cd63a891b9290613842238ff085fb10443a8809a81eb064c8dc80e381c603d4014424b82be092c20886910d9a5204479858d0b0627c41b38a0c849714bc0af93d105fa093412542fd8b06163420892250d9a4f448dc833506ce0bf219ac4e1286a27aa167c4610a2a555427242558af623aa127c44d08961f743a041f5859e45b20dfca0d0af6280a0d7c8a90af6228a0aec9d90af6274a06cc15d0a52527406c8193013e072a0afc1bf02be06bc12a81f5066a27dc6ce824e866b4f4417ec24d13b1057e12a81af03ea057ca4493d10e420a142d48111114508b62838203aa5e51ba0afc15f04aa06bc0fa841105fa051410188f1049e513c1168d99278a142420d888f12b221e2101c1f5237207d410180f90622257a17ed4bf03e9057e12a81af0e420bf40fa815f2902274c0fa81af04aa0d0c21294e082bf06bc0fa815f297d0bf62d4828482bf05140af824f22de25a418682fc835f09540fa81bf0346281c1a481af11de068c1c783351362253436789dd07320e8c4e3894b063e31bc1acc30f12e90cd60d1839f072a2774132d3d9138d06be3a981a3298622bc35f89fd0692111ca5f91b9028a0cd40d78265100d0cd60d189b1088e1acc19a88cd09f21384828434f87e645c21a4c44723723f9c7ea901709c21c4c46642fda986228a12ac1f5037e0952167c831239e112422584f684ab09543a8828b141a068c509841108320b3c50194811b3223cc4db85072a7a2562167c1a31426111c22685a9130a20cc40483190a7622d40a289ec84ab10440d18447089a5344a1786b304aa284c50185a90a72202441981a31426231c131d4c31169095612a82630b460ad6187896e84c75344a41826309c246e212ac411285e068c15a82550b52281c2ea89dc84ab1044a1782b529a21acc0d18447089a14e440391cf059e224c2ea867704aa2772167d4d10d6611342238411285e0ad429c88091066068ca3e8a06856b27dc2ea89d285171d7c3a889e284c71b0430a84470892224c08f90ee83eb07d4212826303e90956224844b04a9098e0d189250892112c33d918d10de1dd412ac50709ed07d60df891f125607d42ea891083eb24ac20c81a3124a11242258507050617041318901106203f421891cf09ee0c3c33b91e111f906fe0df81a3124a07d412a892b050a09fe3a88da483eb06fc13f81f512210a26126892a84ff06fc0d189250b524f4448c41f5837e068c49285a912321b340fa427d905211342258d1d0fb906fea6181be849f347413f4201889a112416741bf837e08040f3824f04fa1c84a5f8145082209fc45185110ebe3344a9f427f888e113422585a9051109f60f394bf028a093c223844d04fa16a429d880924a109f620888a3140614443aa8cd12905093e0d188af0ebe463a100c1a3040222bc4ee824f04fa284a127c1a3115e1d448c74201837e069c1008897049616a412789e30a2216e44188265a39e0992127c5a9088e113428885b910661d44404827f29a108060df9481049a111c2268319116a228c3a885a9130a534441986b328e906fe0d181bf11de22ec10085a911ca1b349e891ab11b22314a61830d10f108060d188ef0892113410086db0aba1dcc41a828b0b71080610088f30ea2093a100c1a311de1c84100875f049a2362100c411088e113422594d1285e1acc10088e4849f1134224824f085e0b3c469424f834623bc3a48677049e0a2e0d1850711dd093e224844b049d0a16226844b26d50956224844b0cf6141c127c80309ed) (ReplayFast.packedGroup 6 0x1ddc61e85b302f20e821dfc509169a16a4080802b0f6650dc3bb8b53106210740bc85b3239e0e845a141ed863207b42078691022230aa0f6c3190a1245bc59b85ab0b7e20cc3cf8831239e45fc0808db503da4aac60e817906ea16cc1d0c6ff0e9e0e842ba43a98b661d446cb43a5882a08c21d0c67708da13f21c3c3b918290df62d585a916990dee2459000832715cc2b7819324b90dd662d8c2b24de2d4a1b9c14d12c10dbe9ee81ce86cb146c801436186c20d942458a0886cb3fdc2528e0286c33f8c7f484991c01093620786cb04990a2e14580e500510d765bd8a3d144e051c53c4359a45629aa14fc2a1053d0cae2f085e50bc60cac91e41998332065c014434f883620c4680883a85170a2c0144127a8a2049a1a4c41b12b10d0e3be87b2866b18ec38e432f8ca6195c01642fda1c23e2c0d88e4c85df149c2b942b58a4200fc0ce84670a910a2e458933c8513068c46642858a4e1ac2104c3f310fd0386070820885070c9493b428188ea131213fc6ef05fa15d213ec75f001d09ee007953f2396137c3af800b136617348c7418b801e1d7c005944d018a0f240c542638b122f8a045d21b0115093e11c83b526b1092e123837482bb144c23084c4801f003c005875d0b46057211dc40f285d083e2d5856882a301f4a99400f82a2003c62e420981e600a20a8c00b0a220c640a8800b169e16aca7285bf17aa20cc207879f0cea46ac91286cf18ae49bc613420188221d44a6892df01361b0410040e78ea21cb40738b7504030264376953282a3002c0a880e302b906fe3a880e6835f1b9c04c40958a4a02520d1c6710cd600b20cdc42d29210576188815c83170c1418b8b7c82bb0c645ea4151860a0c64604414f87f60782096c7b30f4a36d2093d25b09d1047e0a18028801f0c640054005800a003a08dc0050ed9043634f8dae8107051c0a48c3280830a3c061400b80161d442d18041001652ac55180830a0e1d54a41840319a1020e041804180822a42041ca3f14c2002ca558755154654e417c916d14e220cc3cf8db114f6322c0418a2880172a9400583a714e1002e552800b14c20c3c1858a9101f6293a005c0e3001501fe18f83a91a29002e0868a910082002c53d810d152201fc18a8391149e34dc543400b821a2a440058041861e2982005c10d15220104005410d947e50fc3b08891154503ee21485e681c70a84660409582b23b62041ca61080a29ec39883c7292a4f94527407f862a0c3c5278a61069e29ec020c213080e19d46c5402787ca3442006c7632881002e18a8a4e800b020c0028521001600342d9807f29f2009c39786c7012a1d1c37e8040812b043408f856e804f16cc013407f8b66148439587310daa009e1ed83e1025a53dc3a6400d8016098c00293d1285e278c207830f12f5002e002808300fe038c2d5800b069a05140ef824b29c5002e13180e307ee0a2a002c0e301f6002c00283f7029d002e07d8419029d001607d811b029e020c2a9807f04c6038c2d585dd088e002c00285d90ba6112400691671a8e08ec67787a722fe344c68b856d0f3e20c400081e103be16fc0dc81270dbe215442e91fb109e1e04a0881a31a12349c30e93cb0aee121404a8c76801b03ec08d814f010601fc07185ab088e1134224844b02f20034013838f036605440e681d1028a077c3ce87dd1a26066c68b415184c61bbc479402780fe038c2d5844d089610dc3f187dd0e1a343a006c0fb0236053c041855300fe038c2d5844d0896000400684370fc61f943ee879f004e077a006c2630bba003400585d903660d8c0c586de804f000407d811b0106154c0138d0f04c61d443898a030a6a349a0a7c2630515046e03f80e30b5609f2013c00b0bb20d8c45c8795004d03ee69780e300fe16ac1274083829e020c0df87511a5e0824100814f00fe020c0a880e30b561134225859901f61ebc3f488330b7e057420c9167086e046c0bc838f035e073c05a80b3062a54720aec07f029e020c0df815d02a108260a7807f010606fc0a8820901c508060a7807f010606fc3a8815101c60804104c3f702bb26b40ae4201828a01fc07185ab089a112c0ef879d1a5e1f720dfc263037e01fa041c14f00fe098c07185ab089a112c9e880830b3203ec3d787e90f4620cc2df820113c6283410783f70832547c21b91690b0205e408d88f3071e05144f882091169080636680e300fe16ac3a8869125b20f6c1f881df028a15442a686170b361d2c3a6865f00f9020e0a7826301c601fc2d583d7040216040418cf504f623ca041c6cd27a2098c13d89e313e20c6445a80b50a2a46ac041897b060e253a13dc7511a5d08069e88263141a2764348840f0569053e03f826301c616ac142827b029e14bc071807f0b560a142de8831101e098c2ee844d0bb2174c22482010aba1b8442a884f0d6a42620a7c0e300fe16ac14283d50b7a20cc3cf81df07ae2024418880f04c6177422685d908920a0467a82010aba1b8442a878d109e053c937827f1405053e071807f0b561774223800d000a11342e9814f0d6e14e2140c26304f709fc50642658da60d9a131c07f01c616ac226844b299e5562125c50700fd068e2ee85d3066e1ada0cec6f30dd200b20afc145069901fe07181a3033a277403f85ad02be27f203fc1a3033a277403f8a1301c6112c22687210fb6))) (q (q (ReplayFast.packedGroup 6 0x49bc3ce87a10e721f2a04dc0b3079a530c5a8815118c2058414d86590caa117c04d87250cd21c2c0168d5506523174142852707c60fa414e879d24de31641a682d5020a0e32075c0b3079a08e4a7e824105221964432822901d60e0c6a2865f0cc613a21c1c5f100590d2e11a83b5049e10143af83cb28864a0c9f186230bfe0fbc1c991b284ab1454670423584aa08d41a583b51ac62f5a1a5cbed15ae0ed45eb8bc1069610a43af93d90bce15dc5e68b7107062ca21a5cbc1076a2f5c5db93d117ca48ac3d394890f3e49bc5944235846a0d2c35c83ae86970d2c11a8405075e10a42f593d10ebe179c2bb843b071e1cbc359860718422cfc61a85b72459181e1858b19171e4f545d245eb8852179c1858aca875f08d4a3983c90c0d0d2e9ec8235876a09546308aff046a08cc6204235876a09546308235076a318437b82f9181619ec6b781791af6188211acaff046a317212acdb1076a17ac5eb8ad71782522412a8b290d660ebc5e6834b24590ebe3aa8405075e2dc417f8151176d17ae1da85eb08560544304434b8f4e1f241a546098bce181e18583ee8bd70be40a88c0a876b0c3c1da8bcd0bd6530c699815117da35545f4867b198a0e3c1c8839717822dc4a8a86cf0d8a19a433785e9805a067432a871c876b17ac18794c31a66181c5f683b500fe2f021dac3b50bd22b5a1dac609076a34548be83e901fa1dc2303c1510bd70c3c30342a9855246da0b4c3ad02d101f63a892df0d221b3496c83dd07b6487c334807d005a1d2431b871882d31b3c18f806902d1064e1b3819287df0be45bf415188621d4496f815101360f741f780991a8a00b21f7c7510d82487a0a8c5eb0d0a05421c6c15500ce032c99e42dd87de0b741c6462385f22fda063c66f018d01fe18f86cf075a01fc8f7404f8822522c027462186162e5a30ec72519cd182e18e839124fd035643588710f3e1eb406a8d4b25591826187831516e1009e1f48026849f0be4605421b87721bc4a0580b30fea08e46dd8291049e0304082821b0051181e1818bb682c3027ca2a415382a605840144601876a4b122ffc2f9180107ce33d81f2843b087401445fd944e0c3456a45fb86060be456945f1885a08e41db806926b117b6554839d155d174e2e9839723f1174e560839d15cd15b62b68cb688f7174c23d45e58ec250fa2efc39115611776187831914350dfe1db837e8bb31a6c80c45d7a1fe44c42518e6c8ba711f42e74283854210b414145d195662bec0a68ae88b9f19048f382ea8b73132c31d84c483ab0754206829e8ae30e542b88c8a8b6f4b444b245998b5614e22b0c86d0ee615822cac39f139116462838e7a8aef100ca164571828e367a2b7c7cf0ac115b63d688711b6d15a61bc953a8437086c04c4563880a3202041c083167a052c5ae455f820650c20f1c2a703c5157620c89588a9f20cc3cf854e86ab0fa41ef83548a9f45a40a281328a830c445ec41338d9e04ca29fc31116e509161888bc28143091405082908a7753c494494be8a73109467a423382fa08ca29bc41902dd0fc6aad852a878f0fdc2d58419078e16f424183f120b9143e2d589208a1725542e0450387ea0fcc52b413b9792361c59040b7816e04ea27ccb01145a0c3456c4385a7b22a521bfc23929960e140bc87d306fd078e216926682d3078c8f7415982d2056427ac105020e00a2076c42d03aa103415080ed114113c61db8239016e4b52276c30f16410f1e1fb84ed078e354c3ce81b3175113be4908b4889db45a41fb83c70372354a25dc30f163d12e64318bce896b163462444818b122852233c5890b52551222ac3e319cd0fc60d5896a878f16ac2f8437986321152124c37904910d4635083f086970fec1e3434186960d02127c42d049d063e2bd898481eb063c07a402f879600ba143c41f06a1062e015818a825712cc143406f80de04aa097c93f025d078e21681e286a306041a8445d8b560fdc241445b965e082459641498292309222ac30506222eba029c1231bfd013e1148053009e0792229c70d0ae91146386857286f3320c99283790ae911362398653089110ce28384330b81112e4318a7488931bcc32541878c66061a223c4dd0c41111673e81231d95110e306928a8873342c2a444378d32401a1f2c07100ea512a137c6fb005900ae01585a283ff3eb40ff8e3f04b241d20ffc26f2aad07f61f281ff03f910be379854e884f4ed42b744238bca17b432e43ff87fe404c29b8fe6882b1ce47ea440187e244ec34c914087e31a5434f913c80571d7c01543eb87924e121f3cdcb04c237021f2c1ff1c590976716825d1c810f860ce871e87ab4d440d143c7863a051c9c4408b8296162404585ba877f12b42508e5086f70dec80e43a190c62a521c3c10329b10d96219916c83db141c1b2402b9b1245bc015953903da29dc51c889b22da20cc3cf92ad028a0d3454741eda2de00aca9c838703da45b4419879f02be45a20f6d16f00560e840f6438783da45bc01583a1077e20cc41d879f0fd245a49378209028a0d741c38a8487430fcc20c83a1106220ec8bf87e922ce48ac0f882091aa605e451980fd146e0e3c1ce92c5145d0efe8b7802b074354e48b641ed805645bca9c8d35124229fa015d32d03da0c648b78509077e16ac3d98831106645fc8e7879f24de00ac0808db518b6) (ReplayFast.packedGroup 6 0x2caa1c4c389075248b43d6839710e251bc5ec43a980422d0a1cbc7a70f5a1e7c43882b5072751bc5a94389906220cc8bf879f245a0e241e384ec87132d0c15a8bc481bf037c2f98389078e0e361878b26871330f462d829182fa04ee1928d6e81bf20c4419917f0f3e48b406f830f0275037e1488b4281a30a9c08284d101be03421c1c5152461031e2f085e3018d0dc68b1868683db16d40f64363862a0c2c52d4299a4c620ca11ec23d0caa0a621a5c493223d0ca604d847319d50c9633d8c5a86373e5c2ad911685ab01cc05d42b587fa16ac0ef42ad854e4cf2143cd63050d0a6e08093e6850f362401385fb01b2160c013842103a21ffa142d48904f5079e2d5836481b3358c06c41d1a2fe079a001c00303a109262d585a9074e2d8206cc0d9004e0c0c6c4828481b3009c1818027053636c4346824901b235d4143424984920d942d583a716a5092620586cf0e6619bc3628669005a06746cc843315f20cbc226871d0786092214dc02b0ad10a1e1be836483cf20c40fd4027804e04d40f3811317e1079e09a82ad050e2cb42d5829b03cd0ab609a831914cd0a6e09a85a30ea20a6a143d44903cf04d40f38bf5050e2fc401384050ebe4f445f9818f106245fc65b83b117dd079e09a828717e217545fc81e711222cb20f3c135050e2fc401381e717e616a42ea829b90c62fe2143c135061e2eaa09ac027022604d20cad3d114dd06269e88b32826b362415a80270312249c698893d016653ec0bc880102ca0f1420586911aea21dc4268321034a516ca6b91670f4e45fc3cf8831054616aca8285bf01a604d20c4c027050e0b540c4831b0d9e102c399866f0cd206520c4c26505460ab420c818f0a9e06220cac3c50d8a067438e802d0caa18ec0ca857502f2459c8bf87e305360a8c6d38397061e2d920c4c57b20ba062414d431b861e2ed216ac2651b62059a14bc0070e390a1e8cc802684cb16ac2d48b32832b0eac0ca8701071219242ba416790c63032013c02704ca2fd40138adb02fe160c0b393d117e616a42f9851f19ea524c41883d7101e0a1c9b54265804e059c2ea8bf927a22fcc11fc5a910c5059e0138adb17e210640b38bf519ea16a45f9830f0d9a46ac5d54167804e2fc40b38bf9004e0c3c4908bab0b5246ac3668bf282cf009c56d83c7165a009c56d84110d220ea45f9846717dd009e6b1802702ce2ab46d8889115c9059e0138dab15ca2b7465e824f15c1009e0b38d89056a0a5c11f85ab078e009c2c1858d18120994602423f85462cc2013c40b0d9e1cbca8a8db11b12551414d831f075a08fc8f68026852f0a5c1e382a2856b36242b441679b620a7420489ed02ae21440b38d891b1e545415a85a90b12009a15acc07055b0c3c5d940279b1255142de883105360c7c1d6861d004e30341878bb8804f1094013429da2de15a214dc29b17f50a5e56e8c07052e0a72151c30f16390a7656e8baf180e2594598429b861e2eb214ac2cf18a10a465e2896518790a1e279888c850b0be45ea424f8b522482121c2a3267908fe369815b8a4a056c2a6416b8da605ac43a41938da6461a04bc5b319ca1bbc04b819281430c74390922d01421e9a08fc3e704be09e475c40ab8156072408f42399f5a52544c6423584ce3bda0c6c18d260d032e10280ca844f0f749a74015802a00440d24205840a0efc2eb42058936129c2548e54836b3ccc79281b11bc10586736945f092a397a065c49d1cd502b673a914504ce429204dc0ad014600a2021c043013606e40dd8dea81373d640da8e768087436c7a681b71c8d00de0218675235600dc0d395150d9a058402191ab0b4600dc0658713081e03c433a91ad26361b34346951503d6026c80881b91e6d0586a24817082ab18fc016409b834e05c404d8f2d27fe2cfa01bc0370086362407886752356168c38986cb02aa058416593d3044e02ac0e94161808646ac36586c1081e03c433a91ad0e6a1a34152802d0b461c4438980b30532090c02184130546103c0788675235a48e20aac043081e03c433a91ad0b461d7c57f830315c500de0658037161a044c63040cb9a6a010a01bc043081e03c433a85a3235a1d441818c1a804f45fc0138037237a08fc07e80cb267a00a2075c32502aa515a06ac2870dba06042b740a187f21f241568764813705c45af8f2c80ff0edc0504043876a08d40218bd7080a01fc1de86cf0ebe1cfc21e942708a901fe1da804317ae101411a8bc10ebe510c64683cb284e50fc5e6842b0d1a2dc45db83930529010e04d8235076a010ca4d862129360ed41e086cf02a2545463086690cde01fc6208d5518ba1b142f44043846a026c8cc83b5078a0354075875f087a0f8c02140eb8d9e0ed46058b5107fa36c48f78c610636227a06ac3bb049d026e11a834b02260ed461483f90c420ed4a618b5102a2318461480eb1882026c0b0903907be0f6c18e80b3079a0544630842529862d4414d82910cb21954115820501aa316497592d90db619a415a8c5d03120dc465b40d5863a109493785ad0f3a03548bf81ef237a03f417686770e7a1b6c1b191bb0e3508161ef83db07ba530c5a8815118c21c9c3858d55053a31743ce828524de00b462c8d45069a0b8c1c6409b876a03ac62094c316a205446308c290136058610288651aaa31740b08c590d9a50d20b0c31d029a)) (q (ReplayFast.packedGroup 6 0x1e743cf833920f1025e2da8097008e064419481f50b56081c52d8bbb025a141c19e916d02020fec5d788331dd21ddc3cf851b02f249bc0f081df17a6034c0a280eb055a029c0e54207a9ce0be40a88a6a83eb0ca40c88097147204043a88ef4833b0c3c18c8a308323025c0c8819d03c7031c2d594e70741067614b811116a5064604b81910b56083c187892114c9064618c8296813b2d041038b1a812f025c194809d1646079c5d7409d812e0ca40ce809d00fa16ac17c8166813b025c19482f91661025e0c882b10b560ca40ce8047013a2eec1fd81e322da20cc3cf81e103be034c0a281f517a2160404b8bd483c716ac0f1409d83220ac4194819d00fa16ac04e86cd056a0cd42c0886318a90ad62d591870a0e05142df881305690cd64488c5e8323064403e819c8323067419482b10b56078c2d580d10b7a20cc3cf8831056a05140b1d17922fe1b341a681630a9a1494014809f03220cd4a478cb718bd06461dc8191039d0cd64318c4285630ca40ce8047166e2c8c19a807d01a22d4c212872107f2141c1c988630cf621bc43985971ade1dd4425817909ee11b42ab8b4f072e15d45a586f7092a2d0c352831d05621f7a19ac19d00fa141c19a83298652067406c830f00fa16ac181886317710ca60ce832905a201f418785ab10c616ac0238bc322da20c441d917f0fd20c548b3820902f20eba194c19d061e011c58f832900fa2caa194c3f30cf60c546b78cc502f20e441944397816a118428a9059098a11d403340978a42025a0cec397033a0df41da837d07520df444d83b0876b0d9460343b186ca009a1d4c36516610e5e0ce837d072e218c0a88c5a872f06741be8397008e55643cf926f02a20c8a1cbc37d10c605445a941db83b60e4a0cec3970b560ea4187819d22da0c0c418883b176645fc3f4831522ce08245b681790c022f221d7cb73179e18045dc43a9875216ac023830f177a15ec5df830310c6009c44a8bc287530fdc2d5841908ba41742de838f02f220cc3cf930903bd0e5e1878b270b520c0c4318b1d02a22caa1c4c303004d0ce68bf9179067108e65e98b93040e08e219ac5c1106245e41c9432981b21c0c30084ec8647218c615418d8772502c216818d00510a8e685854a852f54d4518426396420c3c5a142559f3244dc2ab911a83130624598416382c611a42a8409d8d9a02d412a84610a2a16e4337809c84670c3c52b41ef8a12290a0d2cb53160e2d0a0ced26f0f3e20cc2d4916c826b523c61e40d986060a8a052c58d0b022bf2023c02123320cb402380d9026a00846b1819d034a16ac2d48db103de029443b82f506f907be5938b2b10ee355459040a5865a011c09a842101b20084119850d014a05e40f787ad10e20bd4a538b52834b0694196804705f204d20d2c32d008e03640d28d630aa604d4010826310ee0c0c0994263865a011c06c81a50b0200846d882630dea2f1c6aa8be084c7154c14b8262834b0cb4023855f026906760238d630ad102ce18c8a3c814b02cca7d40478042011c6ba887702ca0f143a1850d0a4a46540e680a50349011e0109199008d031e5ec811114b5011e6d8819d008e2c9c11f8b2a808f011c0ce85ab018e218c13142978af635545e4426397ce15ec5f5413397a615ec5ea40c7808e06744488021078a2f9c2c380c6808f06740108263164e16a44c2883122fe0f146d8813316562c8421287d523ae05e40234263804216ac2de8831106645fc3cf83c50d9e04cc131942122ce45a407e8179028a32141ab835507c60bb417386431aae073a131c021026636c42d5819d29362f645e28021078a16f420a8830833b0c3c0ce4133878a102c0a98132833b06741318b4d29360082131c19d1b6216a4010949b10c62d4a0cecdb1033a16ac010949b10c6316a11ec32f0e3906766d882630b0e15ec01085ab29ce08f44318322818f1b14367840b1b1e031c3998669005a067414b4323a9361b3c2058c5f18aa031c06887330a521b14334802d065e0ca2131c021078a16ac2de88330f3e545c0a28c8502660c8c010949b10c616f4418917f0d9e00841e2840b1886031c399841d196e19a482e8c5f005a06740bc83350ae908f66b183a083c7218c5ec412d825a2f120dec319146d05be978876f0c7a13220a9c31f1afe054c0b4c1d903c5037e150841280433624010408581be2c02010cdb11ac600840428cbd02d2037c187823f15a905a6580823f15f502166d88d630042021406f830f11222aaa06fc30f15b10216559889116010086063832d050e102c36787330cd205a46b18db1004232f49b88145010a037c0b7823d083216a467a830f179505be20c817d02de0e6450783f50b06098a06fc5b5026e037c61f8c3d188616a429c40dfa45a55143d685a910e2315c5838c5a810b1b1401680df010a06f411ec30f179106f62d4830f0971021620c817d02de0e6450783f5037a0c542c4808516da0f0c11e40df81be04ee61e823f1885037e0be922d22fe20c42f9813b18b50086063832d050e102c36787330cd205a46b18db101be067c01083c709da10640be816f07320fd418a8f6307862c3a010c021187e2d0c2cc8c42804300845a78d5516a50086916917f10620082119cb611aaa2d1206fc0c7065a0a1c20586cf0e6619a40b48d631b62037c0c9814507120f1c1878b210466) (q (ReplayFast.packedGroup 6 0x69ca2480ef04ca162457c851509e2141c11c4265812e0874132832520e207ea132c5a910c60872127c19103c607c40d3802701c6296c005853b0dee35ec1858a48832308740c881e2843b087412785090ebe25da127c21d012e009c0718540843b530c10e81e3012e2a54545848104874f44550421da9860872120c42d06fd087604b838483cf355457841e383ce04440f141e783c6025c14c802701c6079a100c675238d079e1888ad883c7530c14c81e3012e28b49e8823f144d078e14c8a2303c60c3c50d41e381c6009a01cc3f3007106560338005031506260268b4a82d30014033818b147206745474153812e22b45b084050266054a0b3c31916a5054e0a58280825b0d3458540ff812e2a840ce8a4281d74f44580402782a604b4013816701fe16ac07540ff832a03fc096815302ce05a4297802728de21cc3f4855d0311065607f812d02a6059c0b480270322065404a81e307e615741cf87e7198a1f8404b85010c61078ea448191032a025460285070b1a080a0cad489004e025c60483f3073e1a2c66241918a0e23820b4c02710c616a413294890af2301a0b3c153025a03fc002816711222ab20b3c00529122b740b38ae1061e4cb45664167800a52241278adc82a703fc002812d012e2b940138153052e2cd20a9c12d012e03fc0028ae5004e522460683530aba30643f387e10be6305c04a85070e52304a096c1e7074e04b407f809702a64cb417c8b2a82a7001404b84210206531c1c3412d874e03fca448303025902560778515012904b604b867f02ce141c12040eb81d614aa081c0970b5616a45b040ff81fe044409640ff81fe025c0968153182e4f440814153812e009c08181690316019c5728589142a054a0b4c0970a2216a42df883122fe040c65b8153a7b2300a07fc12d19f21eac3ba80ff067a14442cb84fa825b04b40b4818b14aa054c2d4830f032105a601381530b5254e45378169143a0d4c0c8c19514d505a6344806682a7025c225412d874e025c096818b05f22992099c6b30ebe1cba096c097025a0a1c516412d812e019c1b285a92a721a245504103812e0c6460640d9880e0eac0b48153063e4da46bf821c812f054406c80970711036604b80271a82036400281e31a6a04ca06cc7511a82040a04bc097052e0544100812d1a6a0362096c2011a82090c0c84097825a025c0a8800506060c3c69a8acc833b15ec082412d9a8234d40964103821e040a04bc097040235040ce8005156616ac0a8836515b906766a0818b00ce067451140979a82025c0028d3502a217ec56e409782a2043c6a082010ea215a477a823b0202025c51c4201a9860802140c5a9031e147c2bd853c84033504100828082073bd40808102853345bc03342819a6a15a204ac38309a202520f5c06715a653b45594095a0b2118404a809b050201920acc1eb02b203b214bc5ab07e10a1e2c184328043008450f42839b6a336c621427f9b660dba131c4b515ed0926a6a926f17cd07e61828311062e2d92081c10314d507d662a804d18b504ce17c8bba812f025c2d18132812f16ac28380970b7504ce2a9857b02660be460341498ba20524078c14702962d32073c1810ae1025e418883322fe1e7c9158097166100e61cf8106800b044c03380df01e2141c07380050b5616fc418883322fe1e7c01c40f1800a039c2d5806701e2103c348816681e3001407385ab084a1cd40784039a456025a002c0671a6a019c06f85070832039c1fb85ab03ea50e42df8831106645fc3cf91672a0a45a406480392a4e1e1400281f90e420c0c4cb41bfa65a019a0b3c365181903c6283873b0d02059a073c11300ce51240df80f100ce039c59882438a0e0d9433f82418b2e27fa0dfc0f116a609041d38b3081e303c40df80670482098c2d491ab0d9a0924599424181be019a0dfc0670486039c1968507060616fc18a883b16221fa422d8241037d090e12180670a0e50e42df80fd10760fb43f4820909dd098e69a8066848724841818b3481e3019c20780f10cea46b41c441538756054a10dc5ad1af9081e0eb828283eb0aac03341f1834e00820f1c32d050d07860728242811716a4045410587f604120b1c309174d05363af8405002e4b7c39886690ca60f82082c5a9029a031a001c00303a5019e089806681eb01e40b740c7853216f2033c067020a03d4063410583c2041400780c702c6019c0ce818f29022a3a07ac0f504fd07860f0819d018d078608280c702c620c48bf815106b1031e0b181e1020a031a0f0c31102c6041454a8067290208fc547416380ce52040b1419d82a20de20b1c319061e04140b1812d14c9058e52f85a922da10640238503106220ec1a7917f22f21fa452c81f1231a354c1c782d71a062952096c1510ad1041e20d8482820b530c033c50700cd025e013926f180d019e033807d033a16ac04b80fd286e04b42df88330f3e1084033810524de0544603410582a20ec2033c19d025a078c283812d033a16ac04b80fd008e50dc2df8425084220c44198c0d0f3e0414083837500ce058a0cec12d012e2c8c6b98b5305f206460a88b30825b04b404b80fd0b56141ca1c412d833a025c07e841903e21eb4438917f0fc6011c25d83f30412354c1ce80d90e0604b4187821b164104b606c8263025a05de1878b2a825b529433b817681d7) (ReplayFast.packedGroup 6 0x16ac1f8808481d7025c62d8c55009a317a042c02701be001404b8084812b001404b85830109022e07680950b5603ac295879f0fca20cc3d9808a81d7025c0758195031613e2075c039012a15ec07540ef828a556c0ef40eb81d6019c996804f012e03fc18c8c5a81db00e406380ed115a16242c6800f012e0f1c0fa40ed8072031c04b80eb00ce06542bd80ed041e4cb455040ed812e4cb462d40eb812e2c041078a2c818f013c04b80c7298e2aec2c1858d16c601345ad40c7809e025c0338195081e15ec2c08b6116b60ee404ec6cd244a19c4335806924f608f201cc22d013a00e4002809701d616ac1fd8105018e16f40a2814710622bdc584917f196e04b2075c005009e025c55d8b4903a248b204ec22d01390306366917928ee1b6c93d8027198a19dc6a2917f0836037c21691830566090407e8179044246c4123802d25be53cc33786d107ba1c5c68840b9809e001401380df155602e455992cd06162aa205cc005009e009c06f80a1861e2aaa04ec09d0b5602e40608039013a02841fd85ab000a025c585815f018d030601c809d0142009c06f8005012e22b456c830f01d502862d580a1017353a429540a1800a025c0828b08813b025c0278039013a4f645a9409d809e025c01380df02ed022e04b8a9504122a2a01cc08b27a20284045804f037e00e42d585bd106620ec3cf87e90a560274a76932d03d60824568409d944608245104039813a022c05081bf00724cb406080b9001e1b341b381ec8173221405c40c1809e06f45a140b9809e2ac430581ea8073013ca9c8a17007228e2050c08b27a2028404e804f017203042d585bd10661e7c29580ed063207aa076c5ab0b7a20cc3cf92ad029e14ac3f083fb0e42286c511841b11820cc415783d8818302740508111009e54e40608a3881734cb4045409d81164f44045809d017206fc2d58097265a03b4077830d15b20e945e740ef8b56025c51683a5151502e604e808b014203bc05c85910b56025c51694eb15b103be99680ed041e025c1e38a2c814306fc045409d81164f4404ac097009e059c521408b809e022c04a80a1032a03bc04e83f301a64cc408387e711ea54e2069c39f0bbd0276027808b012a02840ca817101de034c03f804f0139034e0278027290e2aca050c0a10c1603440ce831915090346305804f0379028601380a10b5622b40ce8817106220cc8bc879f160e053c61e8af301a6080403340a1809e025c0788831106645e40508809034a2c1c5588405168a16a406840f1809e063c4638a3c8143019c027809722f20f440d240958116013c04a819501de03c405040ef8316065402785ab0b7a20cc3cf852b255a49bc1ae94ed15a90256045809501de019c09988ad033a17f2099c04f00ce03c606085a92a72070455b40c188360fcc027802713f2041ca2c86db071e0e7c2f68677018103be02780ef063254e2077c0270542106ca2c867726a6484a04ac095014222b40ce8a2715f653b405c8ad48143013c04a817127b20282068c133276102e6202802705424cec90940a1809e2acc04ec0f11e650256027802700ce025420782a10cea0df42de88330f3e02740a780d305990276027809506fa013c04b81da8117022c0278103013a062c05094e90171028604b8a43061a2caa04ec04f01fe0c64045c08b0f3e20cc0fd408b811602840ca818b01da009c214804f012e02e45b08abb16922cac068814b072a0c741fc85c110661f2419d85e7013903b6027809716a62a54a768bd88117013c08194e90115034604b81ee811702840ca804f012e0dd404580b9831606540278103012e14ac1248a2c8117013c013842d012e290c5b08abb0a22022c2f38b1a8143013c08180970b7a20cc3cf837502a6025455d819d161102561e8806680ff1014a428026809f530c02781e300fe025420891b90a1219f4366824f04f5013e0f1809522de013c0f88232812b0254088807f009e078c0f8809727a230aa04ac07f009e078c0f893d114ed01fe03f811100fe013c0f181f1047e29e203fc04f03c607c404b802714fe038c122404f809e078c1cf83f31aa61f8c8bc920100fe078c027839f07e6354c3f387e1056605e429b8353012e069c05080ef01720254068826303f5034604a80ef0dee4bbc8f3822703d102e604b85070b82163463386cd059d02860f1804f073e0fcc6a987e70fc21f8c8bf82b302f214dc1a98435012e062c13d85070b7e02841418a8a8143025c01386f71af6544c05c407f809e078c1cf83f31aa61f8c8bc920103c6013c1cf83f31aa61f9c3f085f30832460c07e82b302f214dc1a98097004e312c63586f71af62e9c03f80ed06162f9a03fc0971542062c0b18be680cb1f24050404f80ca013c9e8804f03c601fc2c182852912062c2c481a7152e297c0a683c906162932050d05927160d9a03fc22d0439013e027806582220872027c065009e064413281e301de009c06f81e5028a01fc04a8507043a078c21280d10b1a30ec5e8839501410346101821c80ff30fc1af858d0d9a0a52032c04f043a078c04b806509020a42032c0970275013e0c881e303e2009c11c826502b203bc0688411009e32bca7981e50d9a4894032866900fe01a493d802d0502066423c92ee85032f541858b9484cb002c20886cd2372093e290844e8473093c01381e303e2))))) (q (q (q (ReplayFast.packedGroup 6 0x13e034804e8157173c23f409f813e02aa0b0c161034a06740d78e60827f067c09f93571e49074617382a905d507060e0826904ee41a20e0d0e304da41220dfce890d263a2a0b3c16702a6056417d80d880db19bc036414580964b0205bc515016d028671086b3028a0d5c70d8e170a6a02820dec1bd1bba3c0412c8efa837b06f46ea825b1ba506f61398234836b198c27341af834a124473941ad9f5a42748df8e2a834b05840ce84a7091e398a0cec4ab09520d2a0b0c16128be12b424b911883333d9486f822f218906562e9929b15d106468068191224e15647c941918aaa155c7d24093836a024c0d481b71ecd024e70381ad1bdd0036201800c80c7018c049414b8afe052a01fd4f7007d063e2b0947682970e7c0a582f683173cb46ff924124c906263af804682ef47a41b8417390be321c1308c7a81f303e4a43815881f303e499a80d882db0be408240f9a3720bcc07c810482d30d44200869b0d4645620b1d03704be3872055c1c70155053e25f804b08d500ce129901102c6406413c826d04ee38347da8fdb009200cc220932b10d24e4c0d3902500023cdc7b485590a6a053c8f3881b1ff6493424a882c82c740441298d231ad6407c0b18e0d27223ed415c82691fb64854995871510d23da400090251e6e15640d68535042247f40a7416384a635ac80f901104d609d40b492691f6a3f6c7f586131d3a128c30181631e6d05a60dd81b11fb648547b44005800a2bd20b3c00519a9058e002859282bf00145444159800a29ca0a9c0051525053e002858e829b00146234149800a31020a3c005153d04ee0028c58826f001457f4135800a314a099c00514f904b60028c28820f00145864105800a298a081c00517ad03fe0028aca81e300145c740ef800a2e5a076c00516a103ae0028b5881c7001452040d9800a294206bc0051455034e0028c0a81a3001463040cb800a2a9a063c00518d103060028a9a817300145ef40b387fa035a052c419073205f443d922d07a60db2050c33703722bb204ec83d05d902563ab8095012f10c49fa4095835e5312045c00515262a241c88a7c80a7014c7514037800a00da042c005066600da03fc5ad06e5009e8b78319000a009c8bb4069800a337a033c0cb040a019c2eb849f2205019e2559508809f00145eb8dbd15250086010804f02e501962a685510b3613742e3404f8eba008201cc4df088d008601c92030041011e002918e807300e40238319009b00141878a62808f038c0104039800a00840718bd706222a4a015c0050d7d009e3ae81728043044c14e4005800a36240234007840e0362002c0051122009a002c02b000e025c010800515de00e42c4804d186d00e60138097000e00840028aef0b5655149ec8c22805700ac01385ab000e025c1e383228057001c0108005004e00ac2d5892115d100ae04b8c2b078e2bba013c007009e009c0159487166d00ae003804f004e008406f84ba804300ac9e88020805700ac010800700ca00e4026806729ce01a2026c09715de16342c18c31009a30e2032c02b0042001c032806729da01a699683191775019e2d58007124229da032c5ab012e29fc288850b265a2f0a01cc1bf004100ae01093d1009e001c59b8319146900860158007004e01942d58039004229e4033851129ce1fac5de4021800e16242bd819503160084a738ace80cf29e418c8c2480cb001c0278b3b007216242bd8195155d00e6116802b812e001c53f8511009e040c5a08c3700562bbc2c485c10a1620cc5e18809031646ac359821a8057001c04b8a7f00ce0c641e88c2a800f01fc03280390a1e0194003802b00720fcc00280948073009c01580df000a001c0328039009e01a42d583fb010a022c04e80ef069902762d5800515fa30fc0528c5117aa277c28a82171729022e2d58005009e05240ef879d22f2022c2c481348117523c5784085800a160c0f3402b800e019401c802b08360214045818b013a16ac11885dc813b00ac0328007010a0fcc04ac04f01a645c2045c0850b06182c18c8a20810b065428780d08057001c0328039011616ac04e802b0d9a02540c5800f06ce02142c68bd129ce2a3204ac58315e20254511409d80720194003808b0b56019c99681950af6013c61e8169012b107c36e83428117013c04580699566160c034408b809e019c0ca857b265a2d32003c00711220192015c5b5026e00ac0428589151e539c5e940859446539c569400780ca00e40278027000e001406f8085011601a41f980a106920e7c06087e280d301a45a7408b804e037c002804f011602542c4838c812b001402780a0811716d40348136810b00e42c180b8800f009c21680650072013c00381950316003c37b8069010a14841a686cd06ce1524649805525de05b48f39362810b013c0428589147a0c345934085809e285c6718ab680d32acc2c4858d03122d32003c039009e160c0038ab30632285a003c0390b0215ec027806707720214059840f04761b34912824d0cd601a493d871d000e068a042c40f169a02745a540658072009c04b808b000a037c0428065012a031c29585890b1a1e7c07587e504120c3c5e740c780ca16ac04b8b0115ee2c2c10487e50f3e4ab49378145069a2c22032c04f012e2d245a994c715760c74104839107e6160c2c687e516c601945ad4085818e) (ReplayFast.packedGroup 6 0x29a04fc1eb039207d404f8715029e1c5c4a8409f838e027c0f8934303d60424042800f02620bc2084c09f03ea012c0f584db010a1ed40fd84dd09a6166c08482cb025e496c10f88b2821324f408441fb813e07c49a181eb038e003c178870d0b9107d60fa81f1038e49cc38782f1010a003a0fac1f1013e4d0c07641098212492c5b48319148903b60768ff7201a05847f441f199da07aa0f2c0a51fe903b6076819703be3f8a076cff502d63f9a05aceeb1dce0584772409f83ea027c05a81e503e20c6407641f5813e02d40f281f101da044405a81e5001e07ac0e381f505e212dca6041f583e202d40f2800f038e0ee438688ab188503b6007838f03ea03b454a83b9078a2a041c08a7681db0e3c1fb831514a603b466241f5945e0c5451c41f1a8ba07aa0f2c1eb038e50a42d780db08a212dc9c741318e1a173206dc4532851027e0f58021039245ac1ee81e50262036c9c7809e83df07bc52482ff14d507be18b830516ed07ae0f581ed806e00f20f5c317079600dc01e831901dd02262428470801b022400641e9894600320f3c64f0019078e252800c83bf1284006408f811e00320edc49f0019021e043800c83ab12a400641b98b0a00320d7c57d0019069624c800c833b125c0064197892a00320cac4930019063e248800c8303123c006416d891a00320b5c48b00190586244800c82bf121c0064159895a00320abc4ab00190386253800c81bb038406e404f822a013a0a7c611029d054e21682dc82a30e7c1cc8b82829b174c0ca8ac282974f44007414799da013209fc49b0019013601b804c82774adc290842681af133406b41398b16003209ac27d295a003a099c6e905dd04be165882109cd04b633d8ba681db19ec529408d811a003205bd1cb250e137c49b40818a0a0032036c06d01da479c2578649110e020409c803c80db015c8f384af025e02dc171806d02d1020604091e7095e192428c406d8c924c4c05b82db05be03b402b893f0c3e1924099806d0b3604b409a822905860f5209ac321068252da036c4d90b4e149c03640b7826a043c2708f9b016e479a09ac61f23ce04d4257864926264754324813b28ca51ac2738573099e09ba09dc081280104d68ea8649026a065c989413580ae24fc8f384af0c92020401480cd26524c4c099c5670ad61162096c93f010200a427a80cf007a04142d340eda3ce12bc3248887148e045402b808101da03343b48028820b192404085af23b103b6324888723ce12bca3c4091812235da071c517006d0376872869b21a1036606e80d880cf019c265800c81c31a8c34c90d281bb1a8c21b40d98bb2401206bc0370055032e9e580c789a6470205ccfe10172405a060c00d06f63fc205cc1b903763cf44c38e12814b11bc00640918252048c75f408b8122003203fc4c902c2003202ec36100190136073803c805700ac01ec08b00ba01341d6831f007a10248dc86cf058a5452026c15f00ba00f403f804d2332054c06580d701da041405286dd0302063c05c8146814b035c076810500ba1b3c0a9803d001e1b14144817d014a4dc48dc8d6f062a08ac0ab80e10cee036423c8655089102e60a9805d007a05ac18a80d880ff00f46d5805d8266013401e81530042035c02e808b073e0fcc6a987e3270e52fc0a094710196075403f815880bb01340a98133007a008406b839f07e6354c3f19179007a0174a3780ca8117041402680ec80ff01340a98417026600f401080d7073e0fcc6c2400d81c6003409a807f28ba315203fc00d01c604ec071800d066604d2006c12d0226003403f808b0ec210149e88171288250a409f408b80fe044c5758113001a022c05c926f27a22c0a05cc0c10f3a45fc09694ab018e475c05c93d926ad03060968763285204b205cc12d022617949158ade80ff1334096400d801a0374a4480c122de0c4405c400d81ba52ac00687632852031c03f8285080615b4a16863081bb530c07180dd18aa04ee0888a8c81bb038c06e8134825b00dc0c480c081bb038c2ed80dc81f30f3c6ff40e381f2038c15b919a81f30ccc07140e78ea2011a071c03706320302063c0c701c6022ca6980e3011603e45828c6718ca15fc06384cd1862052c50a8c55001a01fa071c0f9160a319c06384cd0eba30c41fd80e318ca15fc2d68d830526039c3d086b300fe1e643e894630e5e31545f083dd0b2a0bd4183817918264e8c5d040e381c6031a07cc0f918aa021418c8a9c81f34b9c06340eb87363072045c085147603ac6768b5701c6022ca2e8b5b063219ec5a5856d296601fa071c75d0d9a4b64aa480df89b61732045cab501d633b45ab84cd16722d54045814b1695022e07584cd02e22ad467693d9027d01fe045807f1875022e0a6808b0a2e4a1a045ca83029a0c6461d94ab0222312203fc14d28ba31241d38bfd02222a0c18780df178d013607c803d807a1d4401e804d0b460412026c2f902a2056201ec03d01c604b402681590606054c1e8816c809b04cc065811302a601349968147011601fa096cd891ac60414076c30f02a5022e0998153073a04ec045403d825a035c07180ed080a358c9e8875f27b204cc0a3872f007a057a076c15301c6035c02683d11b124cb40a9813301da051a09dcd3701b104b620e8419084a057c0a98563019503b62d6823080d304b4076941f0275)) (q (ReplayFast.packedGroup 6 0x7a48a2405380a6399473a81611cad014e0299105033a43ca029c1e902da4482028c3a301bd013e70381971c0501368a481572271011e70480a91c0d00fe9ca85a4806700cca2e804d006500f60529000806702140198106806f0f6c9744033856e006c015d335005600dc01e80ff008e1d7c18a813680570adc027802b0eba17343ae803f0fa21c54384804f25be035c15b82230a26145c061875d29564f6400b843f19da1724214819f13ca0a6c08781bd0c9200cc03e868a809f00fc1c780d7157e013c9e887d127b202dc56386b315824f54554404f856e17d201fc75d056e00fc55e80c5061e2b0a01fc75d018a0adc015c31515860c2c569401b8bba288c1888ad2800b06e40ec4003807e000c289807b00a2006c0028115005636546ff804f00f201dc7de8f6304be03fc0be80f0809f014400d8005022a00ac6ca93c900a500ae08a802b009e0aac00d8005007e000c008805b01ee3a8c0298123098212f4a01818b1fae3f3c7ea8c951f51016e0088115081a03cc6b0805280a301ec08a81670036001401f800305a20454771811d023237fc7518251098235640228d5d1fa23f5c7ea8f6305aa016c31485571f7a022495e9432807f006c0408005007e01ec77181211fa500fe01f801b012201bc040800500a100fe00d8081022a00fa048c01b0102001408a80ab1b2a01ec04840ab822a004a04ac255063615642aa8f9080fb01f404a85590ab63c4204ac5f71da901460288fd280fb3c5479085571db501ee08a807d007d0146094805100fa00146ff405189fe51e400180f5025201441059521022101460948dfe807f00ac1e7400380a200fc001811500f604c401580f880f701ec04081f103f60a84028803f0006014c1e7840727320b1c26d8347068a154408481d680f7025408a808103f600fc26e927900f60174ac181eb02d50256080803f01ce36fa040c115256a4a8404040518006035c0a6805106260542028c14d00a22e241ca8b8480a34a6c075403f822a000c061401b80fa034c00183170632082c0814003807e006c0018115235248da01fc003148e006e028801a804f3a140ef8e5c803701f40698027000600fc00d809503e2110c32e863b0402052409181e9033a3b0204ac115020207ec01f80950ed2004c10081f103f60a840eb80ab016207a429985311bce3a040ba93d3234502c672a81231d8502ae0ac80a983be380204acddb01de375c0ef8ddc80a3034c001803f022a46a40fd8101015602d201fc03f03e2136c165403f927a496c26d939903f500e60f882cb0bde07ea00dc039000600fc00d8051023a025200dc01b007e1fbc07640959bb601440ce81231d29006e01c800301a607c40fd82a105ce0f6c2188317058e02547aa801a812b034c08a85210103003c18b814e80a3376c02881191bb205846eb403f8072000c03e80d303f64bc4058847b0b9e0bac2d78521007e50d2028cdc51b8e05846e4403981a607c4001807d022a004c18b801b02ca00e4165939d087100e60f881fb0162045433984d5038e003c04a814e803707c40fd82a1022a0a8c2a586730cda166c2908523005a003c0a784310d0a191c90c4003822a006c0098115003601f493c807b000613740c7803925ee03b201cc01b022a01f40409279003a01ec087818f01a6009c94880770006137426f81c90d0a1a0c2d882e509ae0a8404b958300a2169c054810d080e0b0401c8709039e1514967410d8592087c1954051821a01420e4c86700b9063e0698027003604549489279003a043c150862f086205ae18b81118632040e0888b98800701f42e6801b022a02040818002829f0c64a95410380360454040927900f61c5c03f4081808a33fa00dc07d01a6009c08a8103008a006c05f816b0202053c0408f16829f01d40c78071022a020476b8f0f02c2155c783800f0392053a0c7c18f04123c640c08f12841303840cb8f0e831f3c5c788818f1e3505ae08a8045017e01d403984dd03f6040415082eb1a7e10c443382091e123c440b58f1a8413082478281df1e2508260b081971e15081e73e8e85032e39a2081c10102050816052800e8293380c0b08e00820701f406980e79ba204a40fd80e71e2e07a40ce81591e0e3c3c3c18f1881cf13740778f0903c605b478d80e71e2103be0f4819d02b23c1478580e7a5e2560c17581eb10cd027e04f804519f5034606881cc81a74b9c03e40d1a30e542c2a6407d822601a6069831900d20c5c08180ef1a6e039c0684069822a081400783190056009c0a480691aaa01f406842058632051c08880d082070c4418c810284070f3404f42019c0e048c75441fb822a0c640f740d386320c1406941f59cd23a3c2aa8e7c83e30c5c188831916d107ae3ab809683b3029473041d786320c5c5c941c98b5e0f920e3c5af23810556012836b10b5054e49e84e30283208c2724131811e023407f40df8272022c3cb40d5807a0354547859b0d9a1d7496c80df0a91035629780d51446008451c81310f3e49bc06b8a76826300f42d8821515290356547803d0b622a5421285af0016035c53b80d5147216b4aa040d5951e00f42d7800b0b622a5406b8a7701aa2a0433d875d0afe05fc0d3948329a21854208859f0a764e1ca5f8f9f0282197c098815313c904c63548154813f0f2c04f41099e5e0ffa053c1d903ae) (q (ReplayFast.packedGroup 6 0x11c017805b00ea12cc0cb931f01a6037c17580690215016e017812300ce01b467b4047805e044c091825302ee06840828cf70246054c03a84b313de500a017c08504a600bc02d800d2146011a017c05b001a479c0428197268650f4a0d8d93010203fc007802f0226024c0154081812e3a9c040855903be056472d400d84a61e0c0428253001a136c30b808900ae496c11282d3279502268f38253017e04ca006c08902d2094c05f91e719ee1374006815100ae232413885ef230e11f4a0d8135043235340dc81cb0535003609e84dd09a6094c05f8457001a479c62682cb023e0aec0a3847b05d604c48e0801308d5051e12981f905fe295209ed1e704a602fc2f0861f0c360d6c62682eb02d201f406f81030e31022604485e3266619040a3868681134974008801d266604c48f38253017e11ac04481732381037e12980de826706b447686a302c502fe04280be8153131405441258ab203d2084c1c301e5020675380810ab23a0c858825920d903ce09080f1832e06ec08e80f1096e044c068800e81e3044c0cb81bb001e4d0c068d0172002155c7b6406581e24492014c6f502ca021449384690212049408183c50ece34c4369882f0326482c8ca81cd01920454109835500ca056c28e827d0db605e403884ff00524cf407e80f301a2066c33b80a5057e13f2079c0850ad1013e02780f2824b1d9c08c4109924e05941e2919501920a3469840ffa98609ea077c005001d025e753809702b20202064c08503a6012c67d40c7a5760452056c1fd0302075471e8e2904ae3862055c033014a03ba04bcdf31be2077c6fa4089899e134401684790051021e098808880ef040c0924061a01e382c0ce8ff900b6003422b807680b7065ca98400d801a01848f3808700b642bc12f91e7215e3484042914503aa44ec269807d2042025ca0d81350ab23e8a04bc6331a42154c09885a70ace3e8c1b580250f861e4c41392e3027a3d742a3915a80b7016c043c00d221a18ec9da8f8d2a62154c03091e7210e348404385652042025c32e825301561a9c88887112225025e309836920a61a9c12c80aa810f04c409984cf29b65574016407b8e2e053a030c00d1cae39fc02dc6111a4254c48fa801108d606d42698108801b3484326800d1cae021473a80e11cde01ec74385471bd2134c03e91e7204238c402d85530262032c2d380610ace0c046fb407b9cea03847378d2100f6408403ec4d3012d01ee73a80e11cde02143268d2109a6479c718805b0aa604c406585a700c2159c07a8df680b704d4a0d85591bed003602d815900f6021c0068157226601f48f390a50262154c0ac81572266022c69084d30b4e15942b390211f3a02ac0d486a71eae151c8a6407d92624294315941b08fa4ccc7ce84dd1e3a452c76382d9019201f203dc15702b2193489980c7126202b449890a5283650f423e8f9d2042137478e802500f63b1a063c15902ae44cc69081310196417c13980c723ce429426e8ec70262154c69084d30b4e15942b390211f3a0dac01287c30f8a1e4c1c592e313523d5c78e805501fe0d6a02dc64d00b505b655c817d168d058621681d08237046c0b08e69030239c20b0c1d5033a447208dd1391cfa065489240f58d4e02aa03ec17b03ee046c3e2817d046d009e01380f52292078c885405380a61a540e7807d02c205b20afc121023103ce704900d033a3fda023c04701e605640f18fe681e740340f48fe8809f013c0ac81a51fe902a605480f301520724729815f1cc1075e0cb800e82db05b473b41cfa24601f40f48e66839302a40ca81db21dd071e0988103023102fe0258075096602fa080c10114f106f638b811c819b048408e4069819a01a2048c09100d106eea50806881b7036c03441b7aaa601a20dac1c700d104160828068825f04bc03441a1a68e01a20cbcced00d10196032806883235314034418f841601a20c5c1dd00d10626481806882ef478c03441758b9601a20b5c75b00d1059e4a8806882bb27940344125824a01a20aac7d100d105464108068829f50a4034414da5ee01a20a4d2a100d104fe9438068826f474c03441318b5e01a2094c5b100d1048e289806882431d74034411d8b9a01a208cc5c900d104562e3806882231714034410f8b8601a2074c0e900d1043632188db036a00b2084c0690b5e172c385813a820f18dc0bb41038ec601a207fc5e108d503e66a482fd037606cc6fc40f78bf203dc6b28df881ef06dc0d88f2681a701d49b2409583221a8c04a405d898e0172067c15d00d102c606780b11cfa442c12f80d2819f1c5c67480cf04ea097c0b69072819f06840b0825c80d307b40c48068819b033c06691d281eb05640f4910e804f009c73e40f383aa060409f8e4e81e33e542ac912e81df19ec89540eba29254c489240e789a601542a194cc81bf0c540f740918c6e197443392f72aba024201ac0352a524eca069d08f02da38b205bc0b71c0e3f9c0b68ff4816f05240f4819d1fc502c6058819d03d243ea058ce6902c23972055c63302a902a605490fd1ca2067487640a9815207a40b691168153397c0b08e6a812f1594a1e40919206025c6784089ab0604ea040cf731bea09647be407da20e43d40ce8e5880f7497c4d440799c263fc40b6900080ef016c73a8e5703be39fa02dc05b220a0564886405b83c6) (ReplayFast.packedGroup 6 0x4ccc856807d0aa603d48ab4009810a00642368079003e03dc07c854700aa53340db8003037200243879156803f0064236807909ba3db40358085003e39f47658031029e007400491572b061c1cab7825322aa00848339217088a42b4a0780628043094c73e84450069007e00c846d00f202147b6819d0aae324400e81310aea06dc217870f0e0e533412981451d1a039c6f680cb003e028200ec02b001d00660428f6d003200740108e6900f206c402a80571ea6416c014802b001e008c032402b822600aa011ce690362008cac140299eda15d421780238e0e094c00f912c8043006400891f6803b006400891f72249006600994cd09b602147b68019036e006e06881348033533426984dd275a4ee4a988131027606d4ab78c9119a6356c6ef8cb2802701e40a795308013156c2aa8fa0800f168c00d4005810a00f4007400382aa003a000c317010a0004002831501aa05da000c005000e000400c808500060024009801d0046008404282530122560c0c5867b152a290c1fb80511542021c077402180020014042800904a6004c003801d0046024473b81b903ad00760458022802700641298007001200040028091011e004c0198197010a003c052867b1ccd004e0478085000a001c00c819701dd00260f3801d011e0064003800500fe017426d84dd002600242698085004100760008005003a0214011c315144500866438e63036a081200ec08503ce001400c800700fe017426d84dd00260024269808b18ea39cc0da81b9001d004e02e808504a600b2004c05d00fe054416540038026002400380190006017426984dd09b602140028253007204bc1b140138012001c00c800300ba134c26e84db010a00141298469199200e409382cb06c5000e1298085000a001c00c95830122062c00980870296007431e80df04a60bac01080fd00060c5454081f31529004e1298091000e02140028019003a18f406f82eb00265334058401d8122197499c861100a50026003801900fe02a430882530cba18f40489583010a0014014802101bd001603b81c7000200ac0458005000e094cac18091020605ac73e802b010a06e409c80ff0296035c0aa817118d61c5433d8042800b001c000801900fe0174071812309b6071c015813501160012003c253000200dc0048007022a057406c40098002094c01182530002002401b801d000e094c0008009006e00bc00c806f022a047495d870b10461a5c01d80a31a7a1c5c1348d908077490413e933705e100be0988253000200ba003c085290e00ec025825300320004003803701860b5405d8d9508c60bac038809902920bac007809502c2347a01dc2530032000400380370986094c0008022800f00dc0048006806f038c09180c2801312fc01140078012001c01b82eb0fde18f4216809c806f01bc272859d005f05dc011c0850185002630692bb09d601bc004807305d6195c0a681108013011407480ba800f026408340018032094c00080090246001c261805b065d001e011800104a6496c49e80070012048c04281130053094c001831501aa0452004c001010a00641298009208e00a402e9217016100260008253001200a692d802927950026000801904a6008c017800900ba485c1754009810a0022017c01900020214129809100ba00260248203021233ea000c08502260064129802f0012065c1018109001e00dc039863d2aa24dcc01d80912696197499c91a903220114307955d054607940428113035e000405a81830aaa0404192839d1fa100ee0428009005e00dc3f7825300e64dcc02380af024618f4aa8842d021200fc15081a303c20a2c1768cb1114d00de004802f010a044c12980df007e0a8401d8123014e12fc02382eb006e0b9c08383e3053d011e03491848077021404891a905d500760d084e48013002400e811c80430bac21682e907d20a9c8d3824a803b00bc1298019001202a4308870b00761194067818f0ca60cbc38b805f004620f400e92dd021a0b8c170803f010a008465480e5031a09fc0b7403f810a044c12981f106c5008e042811301bd00760428253054a00fc00c80a90c221c2c41e866509c2052402384590a5a008c00e818d1039011e0428113148e0c5406a403b805e006400480a90c22094c32e863d023a1c5c05681fe801300bc0918019016e094c0919583010a044c308865d0c7a011c2ba800f022e00ec0fe8199001215642aa82571eed00ee04282530246560c02385750226003c308865d0c7a1c5c004803b0aaa0192023c123008e1c5c1dc8715038a053c0b380152999011e09182530c22197431e86e2805f0064017804700fe137402e4047805e021400c82530406042404f81230986138419386a1038100be00c802f0406252402380190246130c231802f0406043419380dd04d241aa023c019005e04241018253019203b2017c07f00ba136c02e80850226094c165802d80720d8a00cc02f005a00640bb8105249500b60178019005a04140bb402da6ea048c0de86e28033094c016802f00ea02fc0368018805b094c0178075008e048c01685e108e611dc74e80810cce208c02c81370b4213440338203009202eca09809b251a0c840a1833f06ee067a040c123018d00b6129802f0246016c0168619018d01d6091863b0962184c016805b899e05048b14047810a)))) (q (q (ReplayFast.packedGroup 4 0x15400c808d00662b1c33d8f6122a614d48b040199cfa3a347458ded0a6a04b2008c0850e2a01ec001800d0e2e108c00881b90c9a02940754011810a000450c400d8e2e01ec1db819f000d00260428040800f001c0068009023203040989342800f02140048f6d0022001c0d380c3051e3f840d58f3c800f021400480f3000d0046004810900220214003c0c3051e031400340118012021408480c3051e3db47f081b3202d0036042811d001203c4004812b09b60464098801a8013002408d800d0022006489f81d51d0900660ac80e11ce1004608d800d009a39f2006c1752a6100267b68009004e00640068da31cfa45240d291250022455c26984db09ba479c0308ecb215a099c01287bf0f8a47ec1c5820d1352419c7918151036a11f2008ce7d034a44946d1807c801b00240068011040e05640ce91288023004403e8026802332440ac8dae801b00640048027010a3db400f8559003a04c42ba8573256e149c0a884db09ba018400691930022479c92e8021037e3a12010c15920de3b348598605057a061a006c01f0ab20034013401f9d1e05648af400d801a479c00f8159216603d48ae401f9d1a049471c40198012009c7b680f70a8e00640d88207192201f438c4019804e368c73e915522920694045912509b601843499153030a) (ReplayFast.packedGroup 3 0x3d9c2bf8242801b4f64002400980120032007c1031ed90036002812906220c1400680fb1771003618b853e80130f440024007826202e2002c0cd026204840918005000e04c46e795310e3d001e0068085000e080c06183c90012012c05e807101b6003c178870d00090026004800701d900360038009009d001e0cb941b0242001a004c71700120f34101800d0f06004a006c0850e1e1c5c38a814f00060bc438b8009029e080c1dc8715038a059c00a94cd016d002604287170e2a1c3c004800d0022024400c8087000654c40fa808d015500663878717001a02440c484230002004400487150122001c9da8079299a)) (q (ReplayFast.packedGroup 2 0xac041819f02da3c92000c085000e04c407f80050056035c0a58083001600242128cbf0f4e1e7c05980850262000c360827d000a0f4400b800107d62dba003c00d021e00140898131001e067c01583b3000d003e002802b02fe003a006c13f000900260428129001204c4002802b001605fc089800d033e) (q (ReplayFast.packedGroup 1 0x4c4002800704fa1014a208085000a044c098819f000e03fc001802b0296035c0b8800900021c2494c4009810a00140898131000e03fc06b814b02e2) (ReplayFast.packedGroup 0 0x15f010a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31775 : (runProg 6 (evenMask 217) (s31775,get4 s31775 0) p31775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h24 h39 h56 h64 h79 h80 h102 h103 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s31775 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4670,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),Z5527,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2526 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3986,Z7586,(R u65 Z130 65)⟩,⟨Z1019,Z4838,Z1019,Z1019⟩,⟨Z1815,Z5994,Z1815,Z1815⟩,⟨(R u39 Z2807 39),Z6871,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4135,(R Z7747 u64 64),(R u39 (R u15 Z309 15) 39)⟩,⟨(R u24 Z1209 24),Z5011,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u39 Z2035 39),Z6282,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3045,Z7101,Z3045,Z3045⟩⟩,⟨⟨Z522,Z4374,Z522,Z522⟩,⟨Z1405,Z5339,Z1405,Z1405⟩,⟨Z2247,(R Z6574 u108 108),Z2247,Z2247⟩,⟨Z3359,Z7330,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3730,(R (R Z7481 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z930,Z4739,Z930,Z930⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5593,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2574,Z6803,Z2574,Z2574⟩⟩,⟨⟨Z173,Z4022,(R Z7611 u64 64),Z173⟩,⟨(R u93 Z1070 93),Z4888,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1832,Z6062,Z1832,Z1832⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R Z6933 u16 16) u80 80),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u24 Z363 24),Z4168,(R Z7777 u108 108),(R u24 Z363 24)⟩,⟨(R u93 Z1286 93),Z5090,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7156 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z562,Z4428,Z562,Z562⟩,⟨Z1427,Z5381,Z1427,Z1427⟩,⟨(R u109 Z2322 109),(R Z6646 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3454,(R (R Z7382 u64 64) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,Z7512,(R u1 Z44 1)⟩,⟨Z971,Z4763,Z971,Z971⟩,⟨(R (R Z1657 u80 80) u88 88),Z5658,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),(R Z6832 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z191,Z4060,(R Z7696 u64 64),Z191⟩,⟨Z1138,Z4940,Z1138,Z1138⟩,⟨Z1863,Z6126,Z1863,Z1863⟩,⟨(R u126 (R u124 Z2973 124) 126),Z6992,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4286,Z7808,(R u65 Z440 65)⟩,⟨Z1341,Z5126,Z1341,Z1341⟩,⟨Z2162,Z6390,Z2162,Z2162⟩,⟨Z3245,Z7216,Z3245,Z3245⟩⟩,⟨⟨(R Z591 u16 16),Z4486,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1453,Z5438,Z1453,Z1453⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6718,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3501,(R (R Z7414 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R Z7548 u108 108),(R u1 Z91 1)⟩,⟨(R u24 Z996 24),Z4807,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u102 Z1749 102),Z5746,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2713 113),(R Z6849 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z281,Z4084,(R (R Z7717 u64 64) u108 108),Z281⟩,⟨Z1192,Z4972,Z1192,Z1192⟩,⟨(R u102 Z1969 102),Z6198,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z3021 u60 60),(R (R Z7069 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z499,Z4328,(R Z7850 u64 64),Z499⟩,⟨Z1369,Z5177,Z1369,Z1369⟩,⟨(R Z2212 u47 47),Z6502,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u126 Z3306 126),(R Z7289 u64 64),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4550,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1487 93),Z5472,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2506 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3613,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3708,(R (R Z7466 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z904,Z4676,Z904,Z904⟩,⟨(R u93 Z1532 93),Z5536,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2531 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z156,Z3994,Z7593,Z156⟩,⟨Z1029,Z4844,Z1029,Z1029⟩,⟨Z1820,Z6010,Z1820,Z1820⟩,⟨(R Z2835 u120 120),(R Z6877 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z347 u79 79),Z4142,(R Z7751 u108 108),(R Z347 u79 79)⟩,⟨(R u24 Z1213 24),Z5041,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u39 Z2039 39),(R (R Z6295 u16 16) u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3082 124),(R Z7130 u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4382,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1410,Z5352,Z1410,Z1410⟩,⟨Z2255,Z6590,Z2255,Z2255⟩,⟨Z3375,Z7351,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨Z934,Z4745,Z934,Z934⟩,⟨(R u93 Z1581 93),Z5603,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),Z6809,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z177,Z4027,(R Z7615 u108 108),Z177⟩,⟨(R u93 Z1083 93),Z4905,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1836,Z6078,Z1836,Z1836⟩,⟨(R u113 Z2921 113),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4186,(R Z7786 u64 64),(R u24 Z372 24)⟩,⟨(R u93 Z1299 93),Z5097,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u126 Z3202 126),(R (R Z7188 u16 16) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z567,Z4444,Z567,Z567⟩,⟨Z1441,Z5403,Z1441,Z1441⟩,⟨(R u45 Z2330 45),Z6658,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3463,(R (R Z7400 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,Z7517,(R u65 Z64 65)⟩,⟨Z983,Z4788,Z983,Z983⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5671,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2617 113),Z6836,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4066,Z7701,(R u1 Z195 1)⟩,⟨(R Z1143 u88 88),Z4946,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1869 u108 108),(R Z6142 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u126 Z2979 126),(R Z7018 u108 108),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z472,Z4292,(R (R Z7822 u64 64) u108 108),Z472⟩,⟨Z1349,Z5137,Z1349,Z1349⟩,⟨(R (R Z2183 u108 108) u110 110),Z6410,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R Z3259 u125 125),Z7238,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z605,Z4496,Z605,Z605⟩,⟨(R u124 Z1457 124),Z5447,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u110 110),(R Z6724 u108 108),(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R (R Z2484 u80 80) u108 108) u110 110)⟩,⟨Z3564,(R (R Z7420 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,Z7552,(R u1 Z102 1)⟩,⟨(R u24 Z1000 24),Z4814,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u102 Z1756 102),Z5782,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u126 (R u102 Z2768 102) 126),(R Z6855 u64 64),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z285,Z4098,Z7728,Z285⟩,⟨(R Z1196 u88 88),Z4980,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6214,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u124 Z3028 124),(R (R Z7074 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z503,Z4343,Z503,Z503⟩,⟨Z1377,Z5316,Z1377,Z1377⟩,⟨Z2232,Z6526,Z2232,Z2232⟩,⟨Z3320,(R (R Z7303 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4566,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u93 Z1493 93),Z5494,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2510 113),Z6759,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3619,(R (R Z7447 u16 16) u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R (R (R Z7470 u16 16) u80 80) u108 108),(R u65 Z19 65)⟩,⟨Z908,Z4706,Z908,Z908⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5545,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2551 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z161,Z4000,Z7600,Z161⟩,⟨(R Z1036 u88 88),Z4853,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1824,(R Z6026 u64 64),Z1824,Z1824⟩,⟨(R Z2839 u103 103),Z6884,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4147,Z7760,(R (R Z351 u79 79) u103 103)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5074,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u56 Z2050 56),(R (R Z6310 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3089 124),(R Z7138 u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z546,Z4402,Z546,Z546⟩,⟨Z1414,Z5363,Z1414,Z1414⟩,⟨(R Z2266 u60 60),Z6606,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3422,Z7362,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,Z7490,(R u1 Z36 1)⟩,⟨Z958,Z4753,Z958,Z958⟩,⟨(R u93 Z1594 93),Z5616,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2589 49),Z6813,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z183,Z4032,Z7621,Z183⟩,⟨(R u24 Z1099 24),Z4909,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1847,Z6094,Z1847,Z1847⟩,⟨(R Z2942 u125 125),(R (R Z6944 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z392,Z4256,(R Z7797 u108 108),Z392⟩,⟨Z1310,Z5104,Z1310,Z1310⟩,⟨Z2150,Z6350,Z2150,Z2150⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),(R (R Z7193 u16 16) u80 80),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩,⟨⟨Z574,Z4451,Z574,Z574⟩,⟨Z1445,Z5421,Z1445,Z1445⟩,⟨(R u109 Z2411 109),Z6678,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3488,(R (R Z7405 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R Z7524 u108 108),(R u65 Z68 65)⟩,⟨Z988,Z4794,Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5711,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2652 u60 60),Z6840,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z244,Z4074,Z7706,Z244⟩,⟨Z1148,Z4954,Z1148,Z1148⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6162,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u124 Z2986 124),(R Z7035 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z486,Z4312,(R Z7828 u108 108),Z486⟩,⟨Z1354,Z5143,Z1354,Z1354⟩,⟨(R (R Z2188 u108 108) u110 110),Z6426,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R u126 (R u124 Z3291 124) 126),Z7261,(R u126 (R u124 Z3291 124) 126),(R u126 (R u124 Z3291 124) 126)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4526,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1468 29),Z5454,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2492 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3581,(R (R Z7435 u16 16) u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,Z7578,(R u65 Z116 65)⟩,⟨Z1004,Z4820,Z1004,Z1004⟩,⟨Z1789,Z5962,Z1789,Z1789⟩,⟨(R u126 Z2778 126),(R Z6862 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u102 Z289 102),Z4104,Z7735,(R u102 Z289 102)⟩,⟨Z1200,Z4991,Z1200,Z1200⟩,⟨(R u39 Z1987 39),Z6238,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z3032 124),(R (R Z7079 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z508,Z4348,Z508,Z508⟩,⟨Z1386,Z5322,Z1386,Z1386⟩,⟨(R Z2237 u108 108),(R Z6542 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3328,(R Z7313 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4587,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨Z1500,Z5510,Z1500,Z1500⟩,⟨(R u113 Z2514 113),Z6769,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3635,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R (R Z7475 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z923,Z4735,Z923,Z923⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5576,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2555 113),Z6797,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z165,Z4008,(R Z7604 u64 64),Z165⟩,⟨(R Z1040 u88 88),Z4862,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1828,(R (R Z6042 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z6900 u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u24 Z356 24),Z4163,Z7770,(R u24 Z356 24)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5083,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2074,(R (R Z6318 u16 16) u80 80),Z2074,Z2074⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7146,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z558,Z4418,Z558,Z558⟩,⟨Z1419,Z5372,Z1419,Z1419⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6622,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3434,Z7375,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,Z7496,(R u1 Z40 1)⟩,⟨Z967,Z4757,Z967,Z967⟩,⟨(R (R Z1653 u80 80) u88 88),Z5642,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2603 113),(R Z6817 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z187,Z4050,(R Z7629 u64 64),Z187⟩,⟨(R u24 Z1108 24),Z4915,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1854,(R (R Z6110 u16 16) u80 80),Z1854,Z1854⟩,⟨(R (R Z2969 u60 60) u62 62),Z6965,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4270,(R (R Z7802 u64 64) u108 108),(R (R Z404 u80 80) u88 88)⟩,⟨Z1327,Z5117,Z1327,Z1327⟩,⟨Z2157,(R Z6374 u108 108),Z2157,Z2157⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7199 u16 16) u80 80),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z581,Z4470,Z581,Z581⟩,⟨(R u124 Z1449 124),Z5430,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6702,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3495,(R (R Z7409 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z87,Z3855,Z7537,Z87⟩,⟨Z992,Z4801,Z992,Z992⟩,⟨(R Z1734 u38 38),Z5733,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u124 Z2669 124),Z6844,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z270 u38 38),Z4079,(R Z7713 u108 108),(R Z270 u38 38)⟩,⟨Z1167,Z4965,Z1167,Z1167⟩,⟨(R u102 Z1956 102),Z6178,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u126 Z2991 126),(R Z7061 u108 108),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z492,Z4320,Z7833,Z492⟩,⟨Z1358,Z5152,Z1358,Z1358⟩,⟨Z2199,Z6442,Z2199,Z2199⟩,⟨(R u124 Z3297 124),(R Z7274 u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4531,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5463,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2497 49),Z6739,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3591,(R (R Z7439 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3975,Z7582,(R u65 Z126 65)⟩,⟨(R u24 Z1008 24),Z4831,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1811,Z5974,Z1811,Z1811⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z6866 u108 108),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u102 Z293 102),Z4128,Z7739,(R u102 Z293 102)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5002,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6262,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z3037,(R Z7088 u108 108),Z3037,Z3037⟩⟩,⟨⟨Z512,Z4366,Z512,Z512⟩,⟨Z1394,Z5330,Z1394,Z1394⟩,⟨Z2241,Z6558,Z2241,Z2241⟩,⟨Z3351,Z7324,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4652,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1505 29),Z5520,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2519 113),(R Z6778 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3642,(R (R Z7456 u16 16) u80 80),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R (R (R Z7461 u16 16) u80 80) u108 108),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4671,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1529 93),Z5531,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2528 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z139,Z3988,Z7588,Z139⟩,⟨Z1023,Z4839,Z1023,Z1023⟩,⟨(R Z1817 u103 103),Z5998,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2828,Z6872,Z2828,Z2828⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4136,(R Z7748 u108 108),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5014,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6286,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z3051,Z7125,Z3051,Z3051⟩⟩,⟨⟨(R u15 Z524 15),Z4378,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1407,Z5340,Z1407,Z1407⟩,⟨Z2249,Z6578,Z2249,Z2249⟩,⟨Z3366,Z7345,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3732,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨Z931,Z4740,Z931,Z931⟩,⟨(R u29 Z1568 29),Z5597,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2575,(R Z6805 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z174,Z4023,(R Z7612 u108 108),Z174⟩,⟨(R u93 Z1076 93),Z4889,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1833,Z6066,Z1833,Z1833⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z6935 u16 16) u80 80),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u24 Z365 24),Z4170,(R Z7778 u108 108),(R u24 Z365 24)⟩,⟨(R u93 Z1287 93),Z5091,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7157 u64 64) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z563 u79 79),Z4431,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1430,Z5397,Z1430,Z1430⟩,⟨(R u109 Z2324 109),(R (R Z6650 u64 64) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3458,Z7383,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3797,Z7513,(R u1 Z45 1)⟩,⟨Z972,Z4767,Z972,Z972⟩,⟨(R (R Z1658 u80 80) u88 88),Z5662,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2614 113),Z6833,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z192,Z4062,Z7697,Z192⟩,⟨Z1139,Z4941,Z1139,Z1139⟩,⟨(R Z1865 u108 108),Z6130,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2975 124),Z6995,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z455,Z4287,(R Z7816 u64 64),Z455⟩,⟨Z1344,Z5127,Z1344,Z1344⟩,⟨Z2171,Z6394,Z2171,Z2171⟩,⟨Z3246,(R Z7220 u108 108),Z3246,Z3246⟩⟩,⟨⟨Z593,Z4488,Z593,Z593⟩,⟨(R u124 Z1454 124),Z5442,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2469,Z6720,Z2469,Z2469⟩,⟨Z3503,(R (R (R Z7416 u16 16) u80 80) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R Z7549 u108 108),(R u1 Z92 1)⟩,⟨Z997,Z4808,Z997,Z997⟩,⟨(R u102 Z1750 102),Z5768,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2719 113),Z6850,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4094,Z7718,(R u102 Z282 102)⟩,⟨Z1193,Z4974,Z1193,Z1193⟩,⟨(R (R u102 Z1971 102) u110 110),Z6202,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R Z3023 u60 60),(R (R Z7071 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z500,Z4330,Z500,Z500⟩,⟨Z1370,Z5182,Z1370,Z1370⟩,⟨(R Z2215 u47 47),(R Z6506 u108 108),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 Z3309 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z714,Z4551,Z714,Z714⟩,⟨(R u93 Z1489 93),Z5488,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),Z6751,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3614,(R (R Z7444 u16 16) u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3710,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z11 1)⟩,⟨Z905,Z4690,Z905,Z905⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5537,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u49 Z2532 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z158,Z3996,(R Z7596 u64 64),Z158⟩,⟨Z1030,Z4848,Z1030,Z1030⟩,⟨Z1821,Z6014,Z1821,Z1821⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6880 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4143,(R (R Z7753 u64 64) u108 108),(R (R Z348 u79 79) u103 103)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5046,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u56 (R u39 Z2040 39) 56),(R (R Z6298 u16 16) u80 80),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u124 Z3083 124),Z7131,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z536,Z4383,Z536,Z536⟩,⟨Z1411,Z5353,Z1411,Z1411⟩,⟨Z2257,Z6594,Z2257,Z2257⟩,⟨Z3378,(R Z7352 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R (R Z7486 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z936,Z4746,Z936,Z936⟩,⟨(R u93 Z1583 93),Z5607,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2579 49),Z6810,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z178,Z4028,(R Z7616 u108 108),Z178⟩,⟨Z1095,Z4906,Z1095,Z1095⟩,⟨Z1837,Z6082,Z1837,Z1837⟩,⟨(R u113 Z2927 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z380,Z4187,(R Z7793 u64 64),Z380⟩,⟨Z1304,Z5101,Z1304,Z1304⟩,⟨(R u109 Z2128 109),(R (R Z6343 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R Z7189 u16 16) u80 80),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨Z568,Z4446,Z568,Z568⟩,⟨Z1442,Z5418,Z1442,Z1442⟩,⟨(R u45 Z2333 45),Z6662,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3464,(R (R Z7402 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,Z7519,(R u65 Z65 65)⟩,⟨Z984,Z4789,Z984,Z984⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5692,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2626,Z6837,Z2626,Z2626⟩⟩,⟨⟨(R Z218 u13 13),Z4067,Z7702,(R Z218 u13 13)⟩,⟨(R Z1144 u88 88),Z4947,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1870 u108 108),Z6146,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z7021 u64 64) u108 108),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z475,Z4295,(R Z7823 u108 108),Z475⟩,⟨Z1350,Z5138,Z1350,Z1350⟩,⟨(R (R Z2184 u108 108) u110 110),Z6414,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨(R Z3260 u125 125),(R Z7241 u108 108),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4511,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u124 Z1458 124),Z5448,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6725,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3566,(R (R Z7421 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,Z7553,(R u1 Z103 1)⟩,⟨(R u24 Z1001 24),Z4815,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1762,Z5842,Z1762,Z1762⟩,⟨(R u126 Z2769 126),(R Z6856 u108 108),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u102 Z286 102),Z4099,Z7730,(R u102 Z286 102)⟩,⟨(R Z1197 u88 88),Z4981,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6218,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u124 Z3029 124),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z504,Z4344,Z504,Z504⟩,⟨Z1380,Z5317,Z1380,Z1380⟩,⟨Z2233,(R Z6530 u64 64),Z2233,Z2233⟩,⟨Z3324,(R (R Z7305 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R Z722 u110 110),Z4567,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1494 93),Z5498,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2511 113),Z6760,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3620,(R (R Z7449 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R (R (R Z7471 u16 16) u80 80) u108 108),(R u65 Z20 65)⟩,⟨Z920,Z4707,Z920,Z920⟩,⟨Z1553,Z5550,Z1553,Z1553⟩,⟨(R u113 Z2552 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z162,Z4004,Z7601,Z162⟩,⟨(R Z1037 u88 88),Z4854,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1825,Z6030,Z1825,Z1825⟩,⟨(R u56 Z2841 56),(R (R Z6886 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4148,(R Z7762 u64 64),(R (R Z352 u79 79) u103 103)⟩,⟨(R u24 Z1218 24),Z5077,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u102 Z2067 102),(R (R Z6311 u16 16) u80 80),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u124 Z3091 124),Z7139,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z547,Z4403,Z547,Z547⟩,⟨Z1415,Z5366,Z1415,Z1415⟩,⟨(R Z2268 u60 60),Z6610,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3427,Z7364,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,Z7492,(R u1 Z37 1)⟩,⟨Z959,Z4754,Z959,Z959⟩,⟨(R Z1604 u79 79),Z5632,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2590 49),Z6814,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z184,Z4046,(R Z7622 u64 64),Z184⟩,⟨Z1101,Z4910,Z1101,Z1101⟩,⟨Z1848,(R Z6098 u64 64),Z1848,Z1848⟩,⟨Z2946,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4258,(R Z7798 u108 108),(R (R Z400 u80 80) u88 88)⟩,⟨Z1321,Z5108,Z1321,Z1321⟩,⟨Z2151,Z6358,Z2151,Z2151⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨Z575,Z4452,Z575,Z575⟩,⟨(R u124 Z1446 124),Z5424,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2420 109),Z6690,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3489,(R (R Z7406 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3848,Z7526,(R u65 Z69 65)⟩,⟨Z989,Z4798,Z989,Z989⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5712,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2662 124),(R Z6841 u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z247,Z4075,Z7708,Z247⟩,⟨(R u24 Z1154 24),Z4955,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u102 Z1951 102),(R Z6166 u64 64),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u124 Z2988 124),(R (R Z7038 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z488,Z4314,(R (R Z7829 u64 64) u108 108),Z488⟩,⟨Z1355,Z5147,Z1355,Z1355⟩,⟨Z2189,Z6430,Z2189,Z2189⟩,⟨(R u126 Z3293 126),(R Z7264 u64 64),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4527,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1469 29),Z5457,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2493 49),Z6734,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3582,(R (R Z7436 u16 16) u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,Z7579,(R u65 Z117 65)⟩,⟨Z1005,Z4821,Z1005,Z1005⟩,⟨Z1799,Z5966,Z1799,Z1799⟩,⟨(R u102 Z2779 102),(R Z6863 u108 108),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z290,Z4119,Z7736,Z290⟩,⟨(R u24 Z1202 24),Z4995,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u39 Z1990 39),Z6242,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u124 Z3033 124),(R (R Z7080 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z509,Z4350,Z509,Z509⟩,⟨Z1388,Z5326,Z1388,Z1388⟩,⟨(R Z2238 u108 108),Z6546,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3333,Z7314,Z3333,Z3333⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4588,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u29 Z1501 29),Z5514,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2516 113),(R Z6772 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3637,(R (R Z7453 u16 16) u80 80),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3725,(R (R Z7477 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z925,Z4736,Z925,Z925⟩,⟨(R u29 Z1557 29),Z5580,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2556 113),(R Z6799 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z166,Z4010,(R Z7605 u108 108),Z166⟩,⟨(R Z1041 u88 88),Z4863,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1829,Z6046,Z1829,Z1829⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R Z6902 u16 16) u80 80),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z357,Z4164,Z7774,Z357⟩,⟨Z1254,Z5087,Z1254,Z1254⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z6322 u16 16) u80 80) u108 108),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7152 u108 108),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4420,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1421,Z5375,Z1421,Z1421⟩,⟨(R u109 Z2318 109),(R Z6626 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3439,(R Z7376 u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,Z7497,(R u1 Z41 1)⟩,⟨Z968,Z4758,Z968,Z968⟩,⟨(R Z1654 u88 88),Z5653,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2604 113),Z6829,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z188,Z4051,Z7630,Z188⟩,⟨(R u24 Z1111 24),Z4920,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1856,(R (R Z6111 u16 16) u80 80),Z1856,Z1856⟩,⟨(R Z2970 u60 60),(R Z6970 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4272,Z7803,(R (R Z405 u80 80) u88 88)⟩,⟨Z1328,Z5120,Z1328,Z1328⟩,⟨Z2158,Z6378,Z2158,Z2158⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7200 u16 16) u80 80),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z585,Z4472,Z585,Z585⟩,⟨Z1450,Z5432,Z1450,Z1450⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6706 u64 64),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3496,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3856,(R Z7538 u64 64),Z88⟩,⟨Z993,Z4802,Z993,Z993⟩,⟨(R Z1735 u38 38),Z5737,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u124 Z2674 124),Z6846,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z275,Z4080,(R Z7714 u108 108),Z275⟩,⟨Z1186,Z4966,Z1186,Z1186⟩,⟨(R u102 Z1962 102),Z6182,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2999,Z7066,Z2999,Z2999⟩⟩,⟨⟨Z495,Z4322,Z7834,Z495⟩,⟨Z1359,Z5156,Z1359,Z1359⟩,⟨Z2209,(R Z6446 u64 64),Z2209,Z2209⟩,⟨Z3300,(R (R Z7277 u64 64) u108 108),Z3300,Z3300⟩⟩,⟨⟨Z671,Z4532,Z671,Z671⟩,⟨(R u93 Z1484 93),Z5466,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2498 49),(R Z6741 u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3594,(R (R Z7440 u16 16) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3976,Z7583,(R u65 Z127 65)⟩,⟨Z1009,Z4832,Z1009,Z1009⟩,⟨(R Z1812 u103 103),Z5978,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6867 u108 108),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z294,Z4130,(R Z7740 u64 64),Z294⟩,⟨(R u24 Z1206 24),Z5005,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6266 u108 108),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z3041,Z7089,Z3041,Z3041⟩⟩,⟨⟨(R u15 Z513 15),Z4367,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1395,Z5333,Z1395,Z1395⟩,⟨Z2243,Z6562,Z2243,Z2243⟩,⟨Z3352,(R Z7325 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4654,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1506 29),Z5521,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2521 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3644,(R (R Z7457 u16 16) u80 80),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3684,(R (R Z7462 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z883,Z4672,Z883,Z883⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5532,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u49 Z2529 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z141,Z3990,(R Z7590 u108 108),Z141⟩,⟨Z1024,Z4842,Z1024,Z1024⟩,⟨Z1818,(R Z6002 u108 108),Z1818,Z1818⟩,⟨Z2831,(R Z6873 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z329,Z4138,(R Z7749 u108 108),Z329⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5020,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u39 Z2037 39),(R Z6290 u64 64),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z3079 124),Z7128,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u15 Z525 15),Z4380,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1408,Z5341,Z1408,Z1408⟩,⟨Z2251,Z6582,Z2251,Z2251⟩,⟨Z3372,(R Z7346 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R (R Z7483 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z932,Z4741,Z932,Z932⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5601,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2576 49),Z6807,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z175,Z4024,(R Z7613 u108 108),Z175⟩,⟨(R u93 Z1077 93),Z4893,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,Z6070,Z1834,Z1834⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z6937 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z366,Z4171,(R (R Z7781 u64 64) u108 108),Z366⟩,⟨(R u93 Z1292 93),Z5092,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u126 Z3195 126),(R (R Z7173 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z564 u79 79),Z4432,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R Z1437 u60 60),Z5398,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2326 109),(R (R Z6651 u64 64) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3460,Z7386,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R Z7515 u108 108),(R u65 Z62 65)⟩,⟨Z979,Z4784,Z979,Z979⟩,⟨Z1659,Z5666,Z1659,Z1659⟩,⟨(R u113 Z2615 113),Z6834,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z193,Z4063,(R Z7698 u108 108),Z193⟩,⟨Z1140,Z4942,Z1140,Z1140⟩,⟨(R Z1866 u108 108),Z6134,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u124 Z2976 124),(R Z7008 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z459,Z4288,(R Z7818 u108 108),Z459⟩,⟨Z1347,Z5131,Z1347,Z1347⟩,⟨Z2172,(R Z6398 u64 64),Z2172,Z2172⟩,⟨Z3257,Z7223,Z3257,Z3257⟩⟩,⟨⟨Z594,Z4492,Z594,Z594⟩,⟨(R u124 Z1455 124),Z5443,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R Z2482 u108 108) u110 110),Z6721,(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,⟨Z3505,(R (R Z7417 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R Z7550 u108 108),(R u1 Z99 1)⟩,⟨Z998,Z4812,Z998,Z998⟩,⟨(R u102 Z1751 102),Z5773,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2731 u125 125),Z6851,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u102 Z283 102),Z4095,Z7719,(R u102 Z283 102)⟩,⟨Z1194,Z4978,Z1194,Z1194⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6206 u108 108),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z3025,(R (R Z7072 u16 16) u80 80),Z3025,Z3025⟩⟩,⟨⟨Z501,Z4332,Z501,Z501⟩,⟨Z1374,Z5313,Z1374,Z1374⟩,⟨Z2229,Z6510,Z2229,Z2229⟩,⟨Z3317,(R (R Z7298 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4552,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u93 Z1490 93),Z5489,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),Z6753,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3615,(R (R Z7445 u16 16) u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3715,(R (R (R Z7468 u16 16) u80 80) u108 108),(R u1 Z16 1)⟩,⟨Z906,Z4691,Z906,Z906⟩,⟨(R u93 Z1534 93),Z5541,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2549 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z159,Z3998,Z7597,Z159⟩,⟨Z1031,Z4849,Z1031,Z1031⟩,⟨Z1822,Z6018,Z1822,Z1822⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6882 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4144,Z7754,(R Z349 u103 103)⟩,⟨(R u24 Z1215 24),Z5050,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u56 Z2047 56),(R (R Z6306 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3085 124),(R Z7136 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z541,Z4384,Z541,Z541⟩,⟨Z1412,Z5357,Z1412,Z1412⟩,⟨Z2260,(R Z6598 u64 64),Z2260,Z2260⟩,⟨Z3413,Z7357,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨Z941,Z4750,Z941,Z941⟩,⟨(R u93 Z1590 93),Z5610,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2587 49),(R Z6811 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z180,Z4030,(R (R Z7617 u64 64) u108 108),Z180⟩,⟨(R u24 Z1096 24),Z4907,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1838,Z6086,Z1838,Z1838⟩,⟨(R u113 Z2928 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z383,Z4188,(R Z7795 u64 64),Z383⟩,⟨Z1307,Z5102,Z1307,Z1307⟩,⟨Z2133,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2133,Z2133⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7191 u16 16) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨Z569,Z4448,Z569,Z569⟩,⟨(R u124 Z1443 124),Z5419,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2336 45),Z6666,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3465,(R (R Z7403 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,Z7520,(R u65 Z66 65)⟩,⟨Z985,Z4792,Z985,Z985⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5697,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2628,(R Z6838 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z221 65),Z4070,Z7703,(R u65 Z221 65)⟩,⟨(R Z1145 u88 88),Z4952,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6150,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R Z7026 u64 64),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z478,Z4296,(R Z7824 u108 108),Z478⟩,⟨Z1352,Z5141,Z1352,Z1352⟩,⟨(R (R Z2185 u108 108) u110 110),Z6418,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R Z3261 u125 125),Z7244,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4515,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1459 124),Z5449,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u110 110),Z6729,(R (R (R Z2487 u80 80) u108 108) u110 110),(R (R (R Z2487 u80 80) u108 108) u110 110)⟩,⟨Z3575,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,Z7555,(R u1 Z104 1)⟩,⟨(R u24 Z1002 24),Z4816,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1765,Z5954,Z1765,Z1765⟩,⟨(R u102 Z2770 102),Z6857,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z287,Z4100,Z7733,Z287⟩,⟨(R Z1198 u88 88),Z4984,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z1983 39),(R (R Z6234 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z3030 124),(R (R Z7077 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z506,Z4346,Z506,Z506⟩,⟨Z1381,Z5320,Z1381,Z1381⟩,⟨Z2235,Z6534,Z2235,Z2235⟩,⟨Z3325,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4568,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1496 93),Z5502,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2512 113),(R Z6763 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3632,(R (R Z7450 u16 16) u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R (R (R Z7472 u16 16) u80 80) u108 108),(R u65 Z21 65)⟩,⟨Z921,Z4708,Z921,Z921⟩,⟨(R u29 Z1554 29),Z5566,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2553 113),Z6793,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z163,Z4006,Z7602,Z163⟩,⟨(R Z1038 u88 88),Z4858,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1826,Z6034,Z1826,Z1826⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6892,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z353,Z4152,(R Z7767 u64 64),Z353⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5078,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u102 Z2069 102),(R (R Z6314 u16 16) u80 80),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u124 Z3093 124),Z7143,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z548,Z4404,Z548,Z548⟩,⟨Z1416,Z5367,Z1416,Z1416⟩,⟨(R u45 Z2298 45),Z6614,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3430,(R Z7369 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R Z7494 u108 108),(R u1 Z38 1)⟩,⟨Z960,Z4755,Z960,Z960⟩,⟨Z1606,Z5633,Z1606,Z1606⟩,⟨(R u49 Z2591 49),Z6815,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z185,Z4047,Z7627,Z185⟩,⟨(R u24 Z1106 24),Z4911,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1850,Z6102,Z1850,Z1850⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z6958 u64 64),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R Z402 u88 88),Z4260,(R Z7800 u108 108),(R Z402 u88 88)⟩,⟨Z1322,Z5114,Z1322,Z1322⟩,⟨Z2152,Z6362,Z2152,Z2152⟩,⟨Z3211,(R (R Z7196 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z579,Z4466,Z579,Z579⟩,⟨Z1447,Z5425,Z1447,Z1447⟩,⟨Z2435,Z6694,Z2435,Z2435⟩,⟨Z3491,(R (R Z7407 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3852,(R Z7530 u64 64),(R u65 Z70 65)⟩,⟨(R u24 Z990 24),Z4799,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5716,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2663 124),Z6842,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z259,Z4076,Z7709,Z259⟩,⟨(R u24 Z1155 24),Z4959,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u102 Z1953 102),Z6170,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u126 Z2989 126),Z7059,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z489,Z4316,(R (R Z7831 u64 64) u108 108),Z489⟩,⟨Z1356,Z5150,Z1356,Z1356⟩,⟨Z2197,Z6434,Z2197,Z2197⟩,⟨(R u126 Z3294 126),(R Z7271 u64 64),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4528,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1472 29),Z5458,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2494 49),Z6735,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3585,(R (R (R Z7437 u16 16) u80 80) u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3970,Z7580,(R u65 Z118 65)⟩,⟨(R u24 Z1006 24),Z4825,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1800,(R (R Z5970 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u126 (R u102 Z2780 102) 126),(R Z6864 u108 108),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨(R u102 Z291 102),Z4120,Z7737,(R u102 Z291 102)⟩,⟨(R u24 Z1203 24),Z4997,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u39 Z1996 39),Z6254,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z3034 124),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z510,Z4351,Z510,Z510⟩,⟨Z1391,Z5327,Z1391,Z1391⟩,⟨(R Z2239 u108 108),Z6550,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3335,Z7318,Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4650,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),Z5515,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2517 113),Z6773,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3639,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3726,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨Z926,Z4737,Z926,Z926⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5587,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2557 113),Z6800,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z167,Z4011,Z7606,Z167⟩,⟨Z1042,Z4867,Z1042,Z1042⟩,⟨Z1830,Z6050,Z1830,Z1830⟩,⟨(R u56 Z2852 56),(R Z6931 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u24 Z359 24),Z4166,(R Z7775 u64 64),(R u24 Z359 24)⟩,⟨(R u29 Z1255 29),Z5088,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,(R (R (R Z6323 u16 16) u80 80) u108 108),Z2083,Z2083⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7153 u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4422,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1424,Z5376,Z1424,Z1424⟩,⟨(R u109 Z2319 109),(R Z6630 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3451,(R Z7378 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,Z7498,(R u1 Z42 1)⟩,⟨Z969,Z4761,Z969,Z969⟩,⟨(R Z1655 u80 80),Z5656,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2605 113),Z6830,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z189,Z4052,Z7688,Z189⟩,⟨Z1114,Z4937,Z1114,Z1114⟩,⟨Z1857,Z6114,Z1857,Z1857⟩,⟨(R Z2971 u62 62),Z6983,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4274,Z7804,(R u1 Z408 1)⟩,⟨Z1330,Z5121,Z1330,Z1330⟩,⟨Z2159,Z6382,Z2159,Z2159⟩,⟨(R Z3237 u47 47),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z586 u16 16),Z4475,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1451,Z5436,Z1451,Z1451⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6710 u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3498,(R (R Z7412 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3857,(R Z7546 u108 108),(R u1 Z89 1)⟩,⟨(R u24 Z994 24),Z4803,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1736,Z5738,Z1736,Z1736⟩,⟨(R Z2677 u120 120),(R Z6847 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z276,Z4082,(R Z7715 u108 108),Z276⟩,⟨Z1187,Z4968,Z1187,Z1187⟩,⟨(R u102 Z1963 102),Z6190,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z3018,(R Z7067 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z497,Z4326,(R Z7841 u64 64),Z497⟩,⟨Z1360,Z5172,Z1360,Z1360⟩,⟨(R Z2210 u47 47),Z6494,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u126 (R u124 Z3302 124) 126),Z7278,(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4535,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1485 93),Z5467,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2502 49),Z6742,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3595,(R (R Z7441 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3978,Z7584,(R u65 Z128 65)⟩,⟨Z1017,Z4833,Z1017,Z1017⟩,⟨(R Z1813 u103 103),Z5986,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2796 56),(R (R Z6868 u64 64) u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z300,Z4131,(R Z7741 u108 108),Z300⟩,⟨(R u24 Z1207 24),Z5006,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R (R u39 Z2002 39) u47 47),Z6270,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z3042,Z7091,Z3042,Z3042⟩⟩,⟨⟨(R u15 Z518 15),Z4368,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1396,Z5334,Z1396,Z1396⟩,⟨Z2244,(R Z6566 u64 64),Z2244,Z2244⟩,⟨Z3355,Z7326,Z3355,Z3355⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4655,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1508 29),Z5522,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2524 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3647,(R (R Z7458 u16 16) u80 80),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3707,(R (R Z7464 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z894,Z4675,Z894,Z894⟩,⟨(R u93 Z1531 93),Z5535,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2530 49),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z150,Z3992,Z7592,Z150⟩,⟨Z1025,Z4843,Z1025,Z1025⟩,⟨Z1819,Z6006,Z1819,Z1819⟩,⟨(R (R Z2834 u103 103) u120 120),Z6875,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z332,Z4139,(R Z7750 u108 108),Z332⟩,⟨(R u24 Z1212 24),Z5036,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z6294 u16 16) u80 80),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z3080 124),Z7129,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z528,Z4381,Z528,Z528⟩,⟨Z1409,Z5342,Z1409,Z1409⟩,⟨Z2253,Z6586,Z2253,Z2253⟩,⟨Z3373,Z7349,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R (R Z7484 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z933,Z4744,Z933,Z933⟩,⟨(R u93 Z1580 93),Z5602,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2577 49),Z6808,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z176,Z4026,(R Z7614 u108 108),Z176⟩,⟨(R u93 Z1082 93),Z4897,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1835,(R Z6074 u108 108),Z1835,Z1835⟩,⟨(R u49 Z2895 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u24 Z369 24),Z4172,Z7785,(R u24 Z369 24)⟩,⟨(R u93 Z1293 93),Z5095,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),(R (R Z6339 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 Z3197 126),(R Z7187 u64 64),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z565,Z4442,Z565,Z565⟩,⟨Z1440,Z5402,Z1440,Z1440⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),Z6654,(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩,⟨Z3462,(R (R Z7398 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,Z7516,(R u65 Z63 65)⟩,⟨Z980,Z4785,Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5667,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2616 113),Z6835,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z194,Z4064,Z7700,Z194⟩,⟨(R Z1142 u88 88),Z4945,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1868 u108 108),Z6138,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u126 Z2978 126),(R Z7017 u108 108),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z471,Z4290,(R Z7819 u108 108),Z471⟩,⟨Z1348,Z5132,Z1348,Z1348⟩,⟨Z2182,Z6406,Z2182,Z2182⟩,⟨(R Z3258 u125 125),Z7225,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z599,Z4495,Z599,Z599⟩,⟨Z1456,Z5444,Z1456,Z1456⟩,⟨(R (R (R Z2483 u80 80) u108 108) u110 110),Z6722,(R (R (R Z2483 u80 80) u108 108) u110 110),(R (R (R Z2483 u80 80) u108 108) u110 110)⟩,⟨Z3506,(R (R Z7419 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R (R Z7551 u64 64) u108 108),(R u1 Z100 1)⟩,⟨Z999,Z4813,Z999,Z999⟩,⟨(R u102 Z1755 102),Z5778,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2734,Z6852,Z2734,Z2734⟩⟩,⟨⟨Z284,Z4096,Z7727,Z284⟩,⟨(R Z1195 u88 88),Z4979,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6210,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u124 Z3026 124),(R (R Z7073 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z502,Z4342,Z502,Z502⟩,⟨Z1376,Z5314,Z1376,Z1376⟩,⟨Z2230,Z6518,Z2230,Z2230⟩,⟨Z3319,(R (R (R Z7300 u16 16) u80 80) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4564,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u93 Z1491 93),Z5493,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2509 113),Z6758,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3618,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R (R (R Z7469 u16 16) u80 80) u108 108),(R u1 Z18 1)⟩,⟨Z907,Z4692,Z907,Z907⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5544,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2550 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z160,Z3999,(R Z7598 u108 108),Z160⟩,⟨Z1035,Z4852,Z1035,Z1035⟩,⟨Z1823,Z6022,Z1823,Z1823⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6883 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4146,(R Z7758 u64 64),(R (R Z350 u79 79) u103 103)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5073,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u56 Z2049 56),(R (R Z6307 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3087 124),Z7137,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z542,Z4395,Z542,Z542⟩,⟨Z1413,Z5358,Z1413,Z1413⟩,⟨(R Z2265 u60 60),(R Z6602 u108 108),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3417,(R Z7361 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R (R (R Z7488 u16 16) u64 64) u80 80),Z35⟩,⟨Z957,Z4752,Z957,Z957⟩,⟨(R u93 Z1592 93),Z5611,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2588 49),Z6812,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z182,Z4031,Z7618,Z182⟩,⟨(R u24 Z1098 24),Z4908,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1845,Z6090,Z1845,Z1845⟩,⟨(R u113 Z2933 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z386,Z4254,(R Z7796 u64 64),Z386⟩,⟨Z1309,Z5103,Z1309,Z1309⟩,⟨Z2136,(R (R (R Z6347 u16 16) u64 64) u80 80),Z2136,Z2136⟩,⟨(R u126 (R (R Z3207 u110 110) u125 125) 126),(R (R Z7192 u16 16) u80 80),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩⟩,⟨⟨Z573,Z4450,Z573,Z573⟩,⟨Z1444,Z5420,Z1444,Z1444⟩,⟨(R u109 Z2409 109),(R Z6670 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3467,(R (R (R Z7404 u16 16) u80 80) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3843,Z7522,(R u65 Z67 65)⟩,⟨Z986,Z4793,Z986,Z986⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5710,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u56 Z2647 56),Z6839,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z233 65),Z4072,(R Z7705 u108 108),(R u65 Z233 65)⟩,⟨(R Z1147 u88 88),Z4953,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6154,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R Z7030 u64 64),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z483,Z4311,(R (R Z7826 u64 64) u108 108),Z483⟩,⟨Z1353,Z5142,Z1353,Z1353⟩,⟨(R Z2187 u110 110),(R Z6422 u108 108),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3263 u125 125),Z7246,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z615 u108 108),Z4516,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1460,Z5453,Z1460,Z1460⟩,⟨(R u49 Z2490 49),(R Z6730 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3578,(R (R Z7434 u16 16) u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,(R Z7556 u64 64),(R u65 Z115 65)⟩,⟨Z1003,Z4819,Z1003,Z1003⟩,⟨(R u39 Z1770 39),Z5958,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u126 (R u102 Z2777 102) 126),Z6858,(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨(R u102 Z288 102),Z4103,(R Z7734 u108 108),(R u102 Z288 102)⟩,⟨(R Z1199 u88 88),Z4990,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z1984 39),(R (R Z6235 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z3031 124),(R (R Z7078 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z507,Z4347,Z507,Z507⟩,⟨Z1383,Z5321,Z1383,Z1383⟩,⟨(R Z2236 u108 108),Z6538,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3326,Z7311,Z3326,Z3326⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4572,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5509,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2513 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3633,(R (R Z7451 u16 16) u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u65 Z22 65)⟩,⟨Z922,Z4733,Z922,Z922⟩,⟨(R u29 Z1555 29),Z5571,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2554 113),Z6795,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z164,Z4007,Z7603,Z164⟩,⟨Z1039,Z4861,Z1039,Z1039⟩,⟨Z1827,Z6038,Z1827,Z1827⟩,⟨(R u56 Z2846 56),(R Z6894 u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z354,Z4162,(R Z7769 u108 108),Z354⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5081,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u102 Z2071 102),(R (R Z6315 u16 16) u80 80),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u124 Z3096 124),(R Z7145 u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z554,Z4417,Z554,Z554⟩,⟨Z1418,Z5368,Z1418,Z1418⟩,⟨(R u45 Z2299 45),Z6618,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3433,(R Z7370 u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,Z7495,(R u1 Z39 1)⟩,⟨Z962,Z4756,Z962,Z962⟩,⟨(R (R Z1629 u16 16) u64 64),Z5637,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),Z6816,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z186,Z4048,Z7628,Z186⟩,⟨(R u24 Z1107 24),Z4914,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1851,Z6106,Z1851,Z1851⟩,⟨(R (R Z2968 u60 60) u62 62),Z6962,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4265,(R Z7801 u108 108),(R (R Z403 u80 80) u88 88)⟩,⟨Z1323,Z5116,Z1323,Z1323⟩,⟨Z2156,Z6366,Z2156,Z2156⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7198 u16 16) u80 80),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z580,Z4467,Z580,Z580⟩,⟨(R u124 Z1448 124),Z5426,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2446,(R Z6698 u64 64),Z2446,Z2446⟩,⟨Z3493,(R (R Z7408 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R Z7532 u108 108),(R u65 Z71 65)⟩,⟨Z991,Z4800,Z991,Z991⟩,⟨Z1712,Z5732,Z1712,Z1712⟩,⟨(R u124 Z2668 124),Z6843,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z261,Z4078,Z7710,Z261⟩,⟨(R u24 Z1158 24),Z4961,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u102 Z1954 102),(R (R Z6174 u16 16) u80 80),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u126 Z2990 126),Z7060,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z491,Z4318,(R (R Z7832 u64 64) u108 108),Z491⟩,⟨Z1357,Z5151,Z1357,Z1357⟩,⟨Z2198,Z6438,Z2198,Z2198⟩,⟨(R u124 Z3296 124),(R Z7273 u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4530,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1476 29),Z5459,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2496 49),Z6738,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3589,(R (R Z7438 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3974,(R Z7581 u108 108),(R u65 Z125 65)⟩,⟨(R u24 Z1007 24),Z4827,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1801,(R (R Z5971 u16 16) u80 80),Z1801,Z1801⟩,⟨Z2787,(R Z6865 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u102 Z292 102),Z4126,Z7738,(R u102 Z292 102)⟩,⟨(R u24 Z1204 24),Z5001,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6258,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u124 Z3035 124),Z7082,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z511,Z4352,Z511,Z511⟩,⟨Z1392,Z5329,Z1392,Z1392⟩,⟨(R Z2240 u108 108),Z6554,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3339,Z7323,Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4651,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1503 29),Z5516,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2518 113),Z6774,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3641,(R (R Z7455 u16 16) u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3729,(R (R Z7479 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z927,Z4738,Z927,Z927⟩,⟨(R u29 Z1566 29),Z5588,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2558 113),Z6801,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z172,Z4012,Z7610,Z172⟩,⟨(R u29 Z1044 29),Z4884,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z6058,Z1831,Z1831⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z6932 u16 16) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z360,Z4167,(R Z7776 u108 108),Z360⟩,⟨(R u93 Z1281 93),Z5089,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7154 u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R Z561 u79 79),Z4426,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1425,Z5377,Z1425,Z1425⟩,⟨(R u109 Z2321 109),(R Z6638 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3452,(R Z7379 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,Z7499,(R u1 Z43 1)⟩,⟨Z970,Z4762,Z970,Z970⟩,⟨(R (R Z1656 u80 80) u88 88),Z5657,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),Z6831,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z190,Z4059,(R Z7690 u108 108),Z190⟩,⟨Z1128,Z4939,Z1128,Z1128⟩,⟨Z1860,Z6118,Z1860,Z1860⟩,⟨(R (R Z2972 u60 60) u62 62),Z6984,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4276,(R Z7807 u64 64),(R u65 Z434 65)⟩,⟨Z1335,Z5122,Z1335,Z1335⟩,⟨Z2160,Z6386,Z2160,Z2160⟩,⟨Z3242,Z7202,Z3242,Z3242⟩⟩,⟨⟨(R Z588 u16 16),Z4476,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u124 Z1452 124),Z5437,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z6716 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3500,(R (R Z7413 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R Z7547 u108 108),(R u1 Z90 1)⟩,⟨(R u24 Z995 24),Z4806,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1737 u38 38),Z5742,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2708 113),Z6848,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u102 Z277 102),Z4083,(R Z7716 u108 108),(R u102 Z277 102)⟩,⟨Z1191,Z4969,Z1191,Z1191⟩,⟨(R u102 Z1966 102),Z6194,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z3020 u60 60),(R (R Z7068 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z498,Z4327,(R Z7842 u64 64),Z498⟩,⟨Z1368,Z5173,Z1368,Z1368⟩,⟨(R Z2211 u47 47),Z6498,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u126 (R u124 Z3303 124) 126),Z7288,(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4536,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1486 93),Z5468,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2505 49),(R Z6747 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3596,(R (R Z7442 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3980,Z7585,(R u65 Z129 65)⟩,⟨Z1018,Z4837,Z1018,Z1018⟩,⟨(R Z1814 u103 103),Z5990,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6869,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u15 Z308 15),Z4134,Z7742,(R u15 Z308 15)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5007,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2030,Z6278,Z2030,Z2030⟩,⟨Z3044,(R Z7100 u108 108),Z3044,Z3044⟩⟩,⟨⟨(R u15 Z519 15),Z4370,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1400,Z5335,Z1400,Z1400⟩,⟨Z2246,Z6570,Z2246,Z2246⟩,⟨Z3357,Z7328,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4656,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),Z5526,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2525 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3649,(R (R Z7459 u16 16) u80 80),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31775 ok31775)
