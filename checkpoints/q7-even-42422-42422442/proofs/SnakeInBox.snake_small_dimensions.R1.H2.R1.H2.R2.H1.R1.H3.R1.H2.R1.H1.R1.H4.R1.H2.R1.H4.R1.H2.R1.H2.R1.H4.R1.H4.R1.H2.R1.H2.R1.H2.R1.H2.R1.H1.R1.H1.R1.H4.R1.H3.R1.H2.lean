import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s35842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7986913337) (lf 9002983966861419020308) (lf 57349)) (node (lf 237595) (lf 878297596123529256) (lf 237595) (lf 237595)) (node (lf 31339772813337) (lf 7084360458003596869660) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571222) (lf 1130537656284774412) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 40133315338247) (lf 3473695) (lf 130856380121176) (lf 40133315338247)) (node (lf 6715398561535624495238) (lf 13422362691) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4094074909) (lf 7527136360068471586846) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 1130512369261789222) (lf 15101305037) (lf 15101305037))) (node (node (lf 1171471) (lf 3440973) (lf 1153056756886061112) (lf 1171471)) (node (lf 8707709974640019669132) (lf 6715425569931664982032) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430036103) (lf 7896026213243641315372) (lf 14430036103) (lf 14430036103)) (node (lf 15906676933) (lf 127552476479496) (lf 15906676933) (lf 15906676933))) (node (node (lf 30238650343447) (lf 918813493921341456) (lf 30238650343447) (lf 30238650343447)) (node (lf 33538930286629) (lf 7084360455804573614104) (lf 33538930286629) (lf 33538930286629)) (node (lf 1958091) (lf 7527172402059630149686) (lf 1958091) (lf 1958091)) (node (lf 7584211051) (lf 7969876222341210996748) (lf 7584211051) (lf 7584211051)))) (node (node (node (lf 1597587) (lf 210014640652350) (lf 1153051257046138902) (lf 1597587)) (node (lf 990895282651873420) (lf 963864889196724268) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362543129) (lf 8265006121918684200988) (lf 4362543129) (lf 4362543129)) (node (lf 6510288921) (lf 1130511268676403222) (lf 6510288921) (lf 6510288921))) (node (node (lf 110511187370117) (lf 3375405) (lf 17181868148) (lf 110511187370117)) (node (lf 10920724715757726105608) (lf 16107462768) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 4228243487) (lf 6641602578033813061672) (lf 4228243487) (lf 4228243487)) (node (lf 1826975) (lf 140754334187576) (lf 1826975) (lf 1826975))) (node (node (lf 10671480967) (lf 3539291) (lf 8560262136579375169606) (lf 10671480967)) (node (lf 12819226767) (lf 8855337954478412857360) (lf 12819226767) (lf 12819226767)) (node (lf 12101532535098123534344) (lf 131952938975276) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040927463) (lf 1153012773199069192) (lf 16040927463) (lf 16040927463))) (node (node (lf 100615582834823) (lf 900827138058944536) (lf 100615582834823) (lf 100615582834823)) (node (lf 101716973625493) (lf 8265042148516679974936) (lf 101716973625493) (lf 101716973625493)) (node (lf 1646737) (lf 112163071557696) (lf 1646737) (lf 1646737)) (node (lf 16175194345) (lf 101164599672846) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 13221568645) (lf 3293443) (lf 127554489745446) (lf 13221568645)) (node (lf 417827) (lf 864790095440904244) (lf 417827) (lf 417827)) (node (lf 833265998702641304) (lf 6420223629252828135454) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123159866572952) (lf 14496784472) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 11476787339) (lf 3424567) (lf 1153056755543883812) (lf 11476787339)) (node (lf 101716168319113) (lf 7084252365015470014480) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953575609) (lf 7896026211044618059816) (lf 12953575609) (lf 12953575609)) (node (lf 106994141370981130044981282) (lf 1130533263338471512) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731940489) (lf 3244397) (lf 9076897081329353392216) (lf 9731940489)) (node (lf 12953428137) (lf 6346391613663047041048) (lf 12953428137) (lf 12953428137)) (node (lf 119310502109321) (lf 112161863598126) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129453998121) (lf 9002983960264349253640) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1253401) (lf 900809546141335580) (lf 1253401) (lf 1253401)) (node (lf 65424767508503) (lf 7526983236581629083676) (lf 65424767508503) (lf 65424767508503)) (node (lf 1089988771729391762) (lf 131955086458956) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662515) (lf 9076626824669780443150) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2617434119) (lf 3522833) (lf 118760409858116) (lf 2617434119)) (node (lf 6641602578041397330052) (lf 13087719478) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 2056381) (lf 7527055295275178770462) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 747687708499165220) (lf 1827019) (lf 1827019))) (node (node (lf 95118293049483) (lf 3178821) (lf 7969885253729721565240) (lf 95118293049483)) (node (lf 1417261) (lf 6715371526736136437776) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 117659019165736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 76974940848136) (lf 1876069) (lf 1876069))) (node (node (lf 3557007381) (lf 3539321) (lf 3557007381) (lf 3557007381)) (node (lf 1466419) (lf 8855193843688383250456) (lf 1466419) (lf 1466419)) (node (lf 12249052438445024641036) (lf 8265042163909842763828) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1941613) (lf 101164465455116) (lf 1941613) (lf 1941613))) (node (node (lf 84122774184073) (lf 878296495940796446) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669463) (lf 7084324429206577840156) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151126) (lf 1130512367248523272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 127553281785876) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1138821) (lf 7852597337) (lf 1153051256911921172) (lf 1138821)) (node (lf 1269907) (lf 900812295390167080) (lf 1269907) (lf 1269907)) (node (lf 4362543159) (lf 8264952078723155656732) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 1130494775464869902) (lf 1777753) (lf 1777753))) (node (node (lf 40134926016521) (lf 3195173) (lf 129757942218856) (lf 40134926016521)) (node (lf 8486322024707295297670) (lf 1008918473160097827) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559197) (lf 105563719991326) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 1130533259983028262) (lf 1826911) (lf 1826911))) (node (node (lf 25840603750407) (lf 3391829) (lf 1153030369411907652) (lf 25840603750407)) (node (lf 61026049810447) (lf 8264952072126085890064) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729259987013) (lf 7896071249239915102252) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 135249057988616) (lf 15369543845) (lf 15369543845))) (node (node (lf 47832447049751) (lf 10939924496) (lf 47832447049751) (lf 47832447049751)) (node (lf 64324987297813) (lf 8264952076524132401176) (lf 64324987297813) (lf 64324987297813)) (node (lf 1630351) (lf 8265060179407863906358) (lf 1630351) (lf 1630351)) (node (lf 7449927727) (lf 8560181039900245147660) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 1409359877) (lf 17248944352) (lf 107763145932836) (lf 1409359877)) (node (lf 10551960965571011592206) (lf 11543273516) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 101717107974313) (lf 8855337961075482624028) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510288969) (lf 16845668388) (lf 6510288969) (lf 6510288969))) (node (node (lf 110512261243017) (lf 3522861) (lf 1153012775078117412) (lf 110512261243017)) (node (lf 11342766245) (lf 6346364587667236257808) (lf 11342766245) (lf 11342766245)) (node (lf 12953575599) (lf 94569274638376) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348696) (lf 1130533261996294212) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1187857) (lf 3440993) (lf 8707908146763358076998) (lf 1187857)) (node (lf 131403384938639) (lf 117657408552976) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595147973) (lf 7084369475098456277038) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 1153022668803866632) (lf 16577847527) (lf 16577847527))) (node (node (lf 118208171532435) (lf 10939990040) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702859460757) (lf 112160387203096) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101173961) (lf 8855446067257749012544) (lf 15101173961) (lf 15101173961)) (node (lf 17248952557) (lf 127552879132686) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 135251071254566) (lf 11074183301)) (node (lf 1466531) (lf 1080971125033140276) (lf 1466531) (lf 1466531)) (node (lf 499763) (lf 8264898036627138740254) (lf 499763) (lf 499763)) (node (lf 761883) (lf 15838961772) (lf 761883) (lf 761883))) (node (node (lf 24740957888523) (lf 3391803) (lf 1153022670817132582) (lf 24740957888523)) (node (lf 15637749897) (lf 8855139796094808195088) (lf 15637749897) (lf 15637749897)) (node (lf 17248559293) (lf 7379562412976084877352) (lf 17248559293) (lf 17248559293)) (node (lf 1876163) (lf 140754334449752) (lf 1876163) (lf 1876163))) (node (node (lf 3422740499) (lf 3342703) (lf 1153051262549065832) (lf 3422740499)) (node (lf 16174817453) (lf 7526983234382605828120) (lf 16174817453) (lf 16174817453)) (node (lf 15638012041) (lf 131953073193006) (lf 15638012041) (lf 15638012041)) (node (lf 132506789388457) (lf 1153049057083326472) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 31337759301641) (lf 918820090991370268) (lf 31337759301641) (lf 31337759301641)) (node (lf 93694038668630720082395158) (lf 86871887822876) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7852302357) (lf 1130480481410842632) (lf 7852302357) (lf 7852302357)) (node (lf 2007157) (lf 9002983963562884136974) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10134560903) (lf 3277079) (lf 134153572876356) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 1008911876090257472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 2056383) (lf 7084360459103108497438) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 891802896575283236) (lf 2056403) (lf 2056403))) (node (node (lf 95117487743109) (lf 3342661) (lf 9002983986652628320312) (lf 95117487743109)) (node (lf 11068532865973856059428) (lf 8855193839290336739344) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8412634141899923931268) (lf 7527055302971760164908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 1152999579059339272) (lf 7047258149) (lf 7047258149))) (node (node (lf 99516339626131) (lf 3359103) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405331) (lf 6715389545532692463640) (lf 3691405331) (lf 3691405331)) (node (lf 13758980293) (lf 112162266251316) (lf 13758980293) (lf 13758980293)) (node (lf 62129722466349) (lf 127552744914956) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 119307280507017) (lf 864780749256523806) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015642742935) (lf 8264916049926136627228) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881991) (lf 1130533257969762312) (lf 122610110881991) (lf 122610110881991)) (node (lf 974903) (lf 135249863294996) (lf 974903) (lf 974903))))) (node (node (node (node (lf 1138823) (lf 1693418338862825560) (lf 118757322850326) (lf 1138823)) (node (lf 10478164980977407000588) (lf 963877533915988008) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35737953542185) (lf 7379517370382741323804) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287348809) (lf 1130537656418992142) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 79791760605869319544422404) (lf 3211559) (lf 130857722298476) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 13691805772) (lf 57727112241189) (lf 57727112241189)) (node (lf 1564735) (lf 7896125284738862252062) (lf 1564735) (lf 1564735)) (node (lf 778327) (lf 1130511270958104632) (lf 778327) (lf 778327))) (node (node (lf 9731956875) (lf 3359063) (lf 1153040265016705092) (lf 9731956875)) (node (lf 11142328850567594852390) (lf 8264961079325340647440) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57729259986953) (lf 8265042159511796252716) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 7969732104954111623176) (lf 7047274567) (lf 7047274567))) (node (node (lf 84023517546404981246148614) (lf 702645109250031640) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973740197) (lf 7896026202248525037592) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040648847) (lf 117659958689846) (lf 16040648847) (lf 16040648847)) (node (lf 1974385) (lf 81373390077966) (lf 1974385) (lf 1974385)))) (node (node (node (lf 2483134469) (lf 141303352131776) (lf 129753378816036) (lf 2483134469)) (node (lf 855771350710796430) (lf 819750800632234030) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101717107875993) (lf 8855355975473992138780) (lf 101717107875993) (lf 101717107875993)) (node (lf 123709622509721) (lf 16845832248) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 7379454317793297612932) (lf 3195187) (lf 1153022670682914852) (lf 7379454317793297612932)) (node (lf 12416524455) (lf 7526956208386795044880) (lf 12416524455) (lf 12416524455)) (node (lf 12819226783) (lf 8855220874082240544808) (lf 12819226783) (lf 12819226783)) (node (lf 15101321433) (lf 140754334285892) (lf 15101321433) (lf 15101321433))) (node (node (lf 149534722342924) (lf 3539297) (lf 1153055658313941062) (lf 149534722342924)) (node (lf 11745468561) (lf 5829873772398985314328) (lf 11745468561) (lf 11745468561)) (node (lf 13490512009) (lf 7379562416274619760686) (lf 13490512009) (lf 13490512009)) (node (lf 16577781927) (lf 8707745983091911983112) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782210711) (lf 711654507528044572) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424759956) (lf 123155503644696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16174882961) (lf 112163608428616) (lf 16174882961) (lf 16174882961)) (node (lf 17248952553) (lf 17181032462) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 1105927) (lf 3293449) (lf 118759604551736) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 878307492667850806) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516139) (lf 6641602572536254922782) (lf 516139) (lf 516139)) (node (lf 680011) (lf 16375832692) (lf 680011) (lf 680011))) (node (node (lf 24740957921293) (lf 3350935) (lf 9076770953051996094502) (lf 24740957921293)) (node (lf 3154485291) (lf 6420178585559972954128) (lf 3154485291) (lf 3154485291)) (node (lf 581699) (lf 105564391079976) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 1130537662727225452) (lf 1892547) (lf 1892547))) (node (node (lf 12013723795) (lf 3482023) (lf 1153056760107286632) (lf 12013723795)) (node (lf 16174620817) (lf 86871619387416) (lf 16174620817) (lf 16174620817)) (node (lf 1679563) (lf 8855256909476329340980) (lf 1679563) (lf 1679563)) (node (lf 1080992019110461608) (lf 1153055654153191432) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 48929945329673) (lf 1080953531236483100) (lf 48929945329673) (lf 48929945329673)) (node (lf 93696104730989123407757334) (lf 6715371533333206204444) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308436063285182484) (lf 10402988040) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 7852564533) (lf 9076897040647423164430) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 11208351879) (lf 3391773) (lf 127556637229126) (lf 11208351879)) (node (lf 56628003282983) (lf 13087801408) (lf 56628003282983) (lf 56628003282983)) (node (lf 2056363) (lf 8264952079822667284510) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 1130533259848810532) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 112710479093893) (lf 3260743) (lf 9003056044246666379320) (lf 112710479093893)) (node (lf 11611234469) (lf 7379472327789397770256) (lf 11611234469) (lf 11611234469)) (node (lf 12027736550504451858498) (lf 7379508371979579588652) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852564549) (lf 7969669054559328321544) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516339626117) (lf 3473791) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 8264916047727113371672) (lf 12148170899) (lf 12148170899)) (node (lf 15906480325) (lf 123157382692916) (lf 15906480325) (lf 15906480325)) (node (lf 130307497500845) (lf 135249326424076) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 119309428007061) (lf 963857187447791646) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651925158) (lf 7084333436405832597532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 140747891343368) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805928259798) (lf 7305793440084505690132) (lf 135805928259798) (lf 135805928259798))))) (node (node (node (node (lf 1204363) (lf 1693417238545760312) (lf 1153022669743390742) (lf 1204363)) (node (lf 103914386137229) (lf 783720904101576748) (lf 103914386137229) (lf 103914386137229)) (node (lf 3825639465) (lf 100066027552796) (lf 3825639465) (lf 3825639465)) (node (lf 48934106505241) (lf 1130522263658627092) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 92919001325703) (lf 3326247) (lf 134156391448686) (lf 92919001325703)) (node (lf 31338833158153) (lf 14362894422) (lf 31338833158153) (lf 31338833158153)) (node (lf 532543) (lf 8855401012569777553438) (lf 532543) (lf 532543)) (node (lf 1843423) (lf 1130533261190987832) (lf 1843423) (lf 1843423))) (node (node (lf 96217938911371) (lf 3391835) (lf 1153051260133146692) (lf 96217938911371)) (node (lf 11745452199) (lf 8265006115321614434320) (lf 11745452199) (lf 11745452199)) (node (lf 57730333745161) (lf 8855401020266358947884) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927719) (lf 1153011673687425032) (lf 7449927719) (lf 7449927719))) (node (node (lf 118207768879251) (lf 878297595049787416) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702322573461) (lf 7896071238244798824472) (lf 134702322573461) (lf 134702322573461)) (node (lf 1974477) (lf 7527172407557188288576) (lf 1974477) (lf 1974477)) (node (lf 202317723713640) (lf 9076473702282449567758) (lf 202317723713640) (lf 202317723713640)))) (node (node (node (lf 4630814725) (lf 3195139) (lf 17181212708) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 1080971124630487086) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115288604825) (lf 8855446047466539712540) (lf 106115288604825) (lf 106115288604825)) (node (lf 1008925627905540248) (lf 13288128539) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 1006739467) (lf 3424565) (lf 9003056033251550101540) (lf 1006739467)) (node (lf 128104447402121) (lf 6346382602065745772560) (lf 128104447402121) (lf 128104447402121)) (node (lf 1441187619047702584) (lf 8264952085320225423400) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248821469) (lf 1130534361642156102) (lf 17248821469) (lf 17248821469))) (node (node (lf 9731956877) (lf 3342691) (lf 9076843038133824847960) (lf 9731956877)) (node (lf 16174669993) (lf 7379400274593406222360) (lf 16174669993) (lf 16174669993)) (node (lf 14564270277) (lf 105564793733166) (lf 14564270277) (lf 14564270277)) (node (lf 7584161893) (lf 8707754990291166740488) (lf 7584161893) (lf 7584161893))) (node (node (lf 7896026205551489900690) (lf 878297595318222876) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1499191) (lf 6420178592157042720796) (lf 1499191) (lf 1499191)) (node (lf 712787) (lf 131954818023496) (lf 712787) (lf 712787)) (node (lf 7986913395) (lf 9002758783581515202574) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4764803079) (lf 3408145) (lf 134152767569976) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 963877534855512118) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564861) (lf 8855211861385427648542) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 16846340214) (lf 1810635) (lf 1810635))) (node (node (lf 42333143932933) (lf 3473729) (lf 1153055656166457382) (lf 42333143932933)) (node (lf 15772000427) (lf 7526983229984559317008) (lf 15772000427) (lf 15772000427)) (node (lf 1630403) (lf 109962437656616) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1130538762775740532) (lf 1925283) (lf 1925283))) (node (node (lf 1946329107) (lf 3375481) (lf 1946329107) (lf 1946329107)) (node (lf 1080959579624636560) (lf 7084306412609045069848) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 1679437) (lf 7896071253637961613364) (lf 1679437) (lf 1679437)) (node (lf 1080992018976014504) (lf 6124985642184786214924) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10330573011789929414664) (lf 13087506460) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015777091751) (lf 92369446043676) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 1130494775062216712) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443654324) (lf 101165002326036) (lf 16443654324) (lf 16443654324)))) (node (node (node (lf 13356032135) (lf 3522845) (lf 135253218738246) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 1080973869248479267) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575925) (lf 7379517371482252951582) (lf 4362575925) (lf 4362575925)) (node (lf 6510321693) (lf 140754334023716) (lf 6510321693) (lf 6510321693))) (node (node (lf 7526974222789667537028) (lf 3424585) (lf 1153051259327840312) (lf 7526974222789667537028)) (node (lf 11611185293) (lf 94567664025616) (lf 11611185293) (lf 11611185293)) (node (lf 12027736550504384708614) (lf 8855247897879028072492) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443580645) (lf 101164197019656) (lf 16443580645) (lf 16443580645))) (node (node (lf 810733704834072708) (lf 711647910458277904) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8929043885775664726162) (lf 7895990173451506008088) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121509793800333) (lf 7896071254737473241142) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994218401956012) (lf 8707691942095406694412) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 972878684850667668) (lf 10603749406) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653868811560468630) (lf 8264925057125391384604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 1130512367516958732) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805122822326) (lf 8560181044298291658772) (lf 135805122822326) (lf 135805122822326)))))) (node (node (node (node (node (lf 155655) (lf 7986815065) (lf 1153040261795479572) (lf 155655)) (node (lf 253979) (lf 819747502097350696) (lf 253979) (lf 253979)) (node (lf 3825655861) (lf 7379508363183486566428) (lf 3825655861) (lf 3825655861)) (node (lf 9076770979996205891734) (lf 10403037198) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 13745036271621) (lf 3490079) (lf 134154915053656) (lf 13745036271621)) (node (lf 8486322024707362447522) (lf 13423370312) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4094009373) (lf 7896071241543333707806) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 1130522264866586662) (lf 15101304989) (lf 15101304989))) (node (node (lf 17043571204107) (lf 3457357) (lf 7969885260326791331908) (lf 17043571204107)) (node (lf 1433647) (lf 7084360451406527102992) (lf 1433647) (lf 1433647)) (node (lf 8486466154191170060422) (lf 8264961094718503436332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 129751499767816) (lf 15906676901) (lf 15906676901))) (node (node (lf 47830836387863) (lf 918841536031588368) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638464533) (lf 7379508360984463310872) (lf 31339638464533) (lf 31339638464533)) (node (lf 1663119) (lf 7896107283534492270646) (lf 1663119) (lf 1663119)) (node (lf 7584211047) (lf 8560172032700990390284) (lf 7584211047) (lf 7584211047)))) (node (node (node (lf 7158066364012550996100) (lf 210014640521278) (lf 1153055655092715542) (lf 7158066364012550996100)) (node (lf 8117414155484147122316) (lf 1080971124496269356) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 3825541145) (lf 8855301932278463594524) (lf 3825541145) (lf 3825541145)) (node (lf 729161) (lf 1130512368188047382) (lf 729161) (lf 729161))) (node (node (lf 110512261111941) (lf 3391789) (lf 17181884534) (lf 110512261111941)) (node (lf 10920940896786378440740) (lf 16107044931) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 516143) (lf 6715389554328785485864) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 1130512371275055172) (lf 1843297) (lf 1843297))) (node (node (lf 11745222791) (lf 3318163) (lf 8707836089169320017990) (lf 11745222791)) (node (lf 16040583343) (lf 109960827043856) (lf 16040583343) (lf 16040583343)) (node (lf 12101532535098123517960) (lf 7084360467899201519662) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16577798375) (lf 7969822176946659196936) (lf 16577798375) (lf 16577798375))) (node (node (lf 118207768879239) (lf 918823944382414872) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702591025317) (lf 109961363914776) (lf 134702591025317) (lf 134702591025317)) (node (lf 1974497) (lf 8265105220901695832128) (lf 1974497) (lf 1974497)) (node (lf 16175194345) (lf 107761669537806) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 10000375941) (lf 3326211) (lf 129753513033766) (lf 10000375941)) (node (lf 1351843) (lf 900818886352986164) (lf 1351843) (lf 1351843)) (node (lf 864792845495894168) (lf 6715371534432717832222) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778333) (lf 16846094424) (lf 778333) (lf 778333))) (node (node (lf 7453250302387237781643) (lf 3473719) (lf 7969822193439333613606) (lf 7453250302387237781643)) (node (lf 128105521160357) (lf 7379400270195359711248) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197744825) (lf 8264961092519480180776) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892581) (lf 1130534362850115672) (lf 1892581) (lf 1892581))) (node (node (lf 1187981) (lf 3162479) (lf 1153055659521900632) (lf 1187981)) (node (lf 11611218065) (lf 6420178589958019465240) (lf 11611218065) (lf 11611218065)) (node (lf 128106595131529) (lf 117659421818926) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047028777) (lf 9076770936559321677832) (lf 7047028777) (lf 7047028777))) (node (node (lf 13745439023113) (lf 900805692213452828) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424633258023) (lf 7895918118056491204636) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852466245) (lf 123159664394326) (lf 7852466245) (lf 7852466245)) (node (lf 16577880275) (lf 1153022669206519822) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4764917767) (lf 3195157) (lf 127556503011396) (lf 4764917767)) (node (lf 8412526040113757855906) (lf 900827140743299136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564851) (lf 7895990176750040891422) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 1130494776941264932) (lf 2056415) (lf 2056415))) (node (node (lf 112710479093899) (lf 3195205) (lf 1153030368606601272) (lf 112710479093899)) (node (lf 59926403964965) (lf 7084306408210998558736) (lf 59926403964965) (lf 59926403964965)) (node (lf 125907840344261) (lf 8855446054063609479208) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 78074452492296) (lf 7315726437) (lf 7315726437))) (node (node (lf 83417800140907063963435012) (lf 3187075) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691421747) (lf 92369177608216) (lf 3691421747) (lf 3691421747)) (node (lf 12249124496039062568972) (lf 109963242962996) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 59930564993069) (lf 107761535320076) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 101715094462613) (lf 878297595452440606) (lf 101715094462613) (lf 101715094462613)) (node (lf 100617327796375) (lf 7379472334386467536924) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 1130522262853320712) (lf 119311441748167) (lf 119311441748167)) (node (lf 974963) (lf 129752305074196) (lf 974963) (lf 974963))))) (node (node (node (node (lf 1204357) (lf 7852597305) (lf 1153055654958497812) (lf 1204357)) (node (lf 1269899) (lf 900812289283219496) (lf 1269899) (lf 1269899)) (node (lf 31339772715033) (lf 8855247889082935050268) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288983) (lf 1130504671069667342) (lf 6510288983) (lf 6510288983))) (node (node (lf 79790579942186610048679940) (lf 3260709) (lf 134155988795496) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 1080976068271767619) (lf 1384489) (lf 1384489)) (node (lf 12685058221) (lf 7527172388865490616350) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 1130537658029604902) (lf 6510338135) (lf 6510338135))) (node (node (lf 9961448974183116652550) (lf 3424597) (lf 8560262135479863541828) (lf 9961448974183116652550)) (node (lf 34637770711055) (lf 98965710602256) (lf 34637770711055) (lf 34637770711055)) (node (lf 40136939708425) (lf 8265006130714777223212) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 17180983304) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 84022336846697872777953286) (lf 9664225296) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93091568025198314593337380) (lf 98966247473176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1958111) (lf 112162400469046) (lf 1958111) (lf 1958111)) (node (lf 13503521126143666995246) (lf 8560262104693537964044) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 2483101701) (lf 17248944320) (lf 108862657576996) (lf 2483101701)) (node (lf 10551960982613777399830) (lf 13087637548) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 101717107974297) (lf 109961632350236) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288921) (lf 11141341222) (lf 6510288921) (lf 6510288921))) (node (node (lf 6198790635083801870468) (lf 3359023) (lf 8560118002699601379364) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 6420151563962208682000) (lf 101716168335525) (lf 101716168335525)) (node (lf 12953575583) (lf 6715398561528040243240) (lf 12953575583) (lf 12953575583)) (node (lf 193520556818524) (lf 1130534361507938372) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 9346855575561) (lf 3473761) (lf 9003056051943247773766) (lf 9346855575561)) (node (lf 8781505959233624260750) (lf 8855446040869469945872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 110514274869385) (lf 7896026214343152943150) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 7305793433487435923464) (lf 16040911047) (lf 16040911047))) (node (node (lf 118209782145171) (lf 10201096216) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702322458773) (lf 8265105198911463276568) (lf 134702322458773) (lf 134702322458773)) (node (lf 16174915785) (lf 123158187999296) (lf 16174915785) (lf 16174915785)) (node (lf 17248952557) (lf 129751902421006) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 17181229094) (lf 13221666949)) (node (lf 1351717) (lf 12080930868) (lf 1351717) (lf 1351717)) (node (lf 499755) (lf 8855193846986918133790) (lf 499755) (lf 499755)) (node (lf 778323) (lf 16846258284) (lf 778323) (lf 778323))) (node (node (lf 42333143932939) (lf 3473723) (lf 1153029267886997542) (lf 42333143932939)) (node (lf 128105521160329) (lf 85771570872336) (lf 128105521160329) (lf 128105521160329)) (node (lf 17248559289) (lf 7527136365566029725736) (lf 17248559289) (lf 17248559289)) (node (lf 1876131) (lf 1130533264412213352) (lf 1876131) (lf 1876131))) (node (node (lf 10134659219) (lf 3375473) (lf 1153052362060709992) (lf 10134659219)) (node (lf 16174653585) (lf 7895918115857467949080) (lf 16174653585) (lf 16174653585)) (node (lf 128107668906121) (lf 7084369478396991160372) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108474212521) (lf 9003074032256896827400) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 48929945346057) (lf 963859940924637212) (lf 48929945346057) (lf 48929945346057)) (node (lf 93696104730989123407855654) (lf 6346436651858344083484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262711205956) (lf 1130481580922486792) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 958579) (lf 9076770939857856561166) (lf 958579) (lf 958579)))) (node (node (node (lf 11208302727) (lf 3424537) (lf 135253084520516) (lf 11208302727)) (node (lf 1368103) (lf 12885426211) (lf 1368103) (lf 1368103)) (node (lf 1466539) (lf 7379508364282998194206) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 1130512369127571492) (lf 1728667) (lf 1728667))) (node (node (lf 95118293082253) (lf 3162439) (lf 9076770962947600744504) (lf 95118293082253)) (node (lf 11068532857727317475340) (lf 92368640737296) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1026930679425286276) (lf 8264925065921484406828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852630117) (lf 81372987424776) (lf 7852630117) (lf 7852630117))) (node (node (lf 86321931657349) (lf 3383707) (lf 86321931657349) (lf 86321931657349)) (node (lf 7717969971) (lf 7084324427007554584600) (lf 7717969971) (lf 7717969971)) (node (lf 13758980237) (lf 8855401024664405458996) (lf 13758980237) (lf 13758980237)) (node (lf 59930162339885) (lf 129751768203276) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 119309428007063) (lf 878307491057238046) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802505322663) (lf 8855211860285916020764) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610110881943) (lf 1130534357481406472) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 17181081620) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1204359) (lf 1693418338862825528) (lf 129752439291926) (lf 1204359)) (node (lf 10478164998020038606868) (lf 1080971124227833896) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35737953542169) (lf 7527091322972686172188) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288983) (lf 1130494775867523092) (lf 6510288983) (lf 6510288983))) (node (node (lf 79791760605869320014209030) (lf 3227943) (lf 134156257230956) (lf 79791760605869320014209030)) (node (lf 31338833174537) (lf 14362001443) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362592311) (lf 8265060166213724373022) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 1130512370469748792) (lf 6376054815) (lf 6376054815))) (node (node (lf 87420906365063) (lf 3424599) (lf 8707908145663846449220) (lf 87420906365063)) (node (lf 11142328842320922066958) (lf 8855256889685120040976) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 57730333745221) (lf 109962706092076) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 8560027915313891016712) (lf 7047274535) (lf 7047274535))) (node (node (lf 84023517546408279848181766) (lf 878288798956634136) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101716973740181) (lf 8264961083723387158552) (lf 101716973740181) (lf 101716973740181)) (node (lf 1071978770662473870) (lf 8855446061760190873654) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856946281) (lf 82472901722126) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 4630618117) (lf 141303352131776) (lf 130852890460196) (lf 4630618117)) (node (lf 999886538786652302) (lf 864786796906020910) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115288703145) (lf 112160655638556) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311441666201) (lf 13153894427) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 7379454317793767399558) (lf 3277107) (lf 1153029267752779812) (lf 7379454317793767399558)) (node (lf 11342766217) (lf 8264825971336519286800) (lf 11342766217) (lf 11342766217)) (node (lf 1581121) (lf 95668786282536) (lf 1581121) (lf 1581121)) (node (lf 141302345490649) (lf 1130522267014070342) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 149534722342920) (lf 3162467) (lf 1153056757825585222) (lf 149534722342920)) (node (lf 16174669997) (lf 6420169582758764707864) (lf 16174669997) (lf 16174669997)) (node (lf 128107668906183) (lf 7527136368864564609070) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 1153029265873731592) (lf 15503777959) (lf 15503777959))) (node (node (lf 118209782145159) (lf 878288799225069596) (lf 118209782145159) (lf 118209782145159)) (node (lf 9002839869819446395028) (lf 131951596797976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16175079569) (lf 117661166649416) (lf 16175079569) (lf 16175079569)) (node (lf 1974505) (lf 1153011674090078222) (lf 1974505) (lf 1974505)))) (node (node (node (lf 1006706695) (lf 3326217) (lf 127555697705016) (lf 1006706695)) (node (lf 88255274414894044227608610) (lf 900819991971561526) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 516123) (lf 7084324430306089467934) (lf 516123) (lf 516123)) (node (lf 12765570287955020955674) (lf 16846323828) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 42333143965709) (lf 3375425) (lf 8707908129171172032550) (lf 42333143965709)) (node (lf 90068884478223274941366282) (lf 6641539514444890226704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 614467) (lf 7896107275837910876200) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 140753326931995) (lf 1892515) (lf 1892515))) (node (node (lf 14161207443) (lf 3539313) (lf 1153055660864077932) (lf 14161207443)) (node (lf 16174817425) (lf 6420223625954293252120) (lf 16174817425) (lf 16174817425)) (node (lf 15772262603) (lf 100067638165556) (lf 15772262603) (lf 15772262603)) (node (lf 8855486620552901755048) (lf 1153056753664835592) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 48932092846101) (lf 1080971123422527516) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107957927) (lf 7895963154052764991516) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262711091220) (lf 16845438984) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 958517) (lf 82473304375316) (lf 958517) (lf 958517)))) (node (node (node (lf 13355835527) (lf 3440925) (lf 129755660517446) (lf 13355835527)) (node (lf 88858040197222780681601030) (lf 918844280247222339) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 2056347) (lf 8855247890182446678046) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 1130534359360454692) (lf 1810525) (lf 1810525))) (node (node (lf 112711552835717) (lf 3293511) (lf 9076843020541638803512) (lf 112711552835717)) (node (lf 11611234445) (lf 7527046280379342618640) (lf 11611234445) (lf 11611234445)) (node (lf 12027664485213765386246) (lf 7527082324569524437036) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852564517) (lf 1153003977105915912) (lf 7852564517) (lf 7852564517))) (node (node (lf 702645114753925252) (lf 3506559) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16308936883) (lf 8855211858086892765208) (lf 16308936883) (lf 16308936883)) (node (lf 13758931085) (lf 131953475846196) (lf 13758931085) (lf 13758931085)) (node (lf 1080994218402152652) (lf 17181016076) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 119309428007049) (lf 963877533244899358) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076653869361651925142) (lf 7379481341585722294300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 140754333794312) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805928259766) (lf 7969876226739257507860) (lf 135805928259766) (lf 135805928259766))))) (node (node (node (node (lf 1335435) (lf 2056435) (lf 1153030366324899862) (lf 1335435)) (node (lf 846763051944411276) (lf 878297596391964716) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 3825639449) (lf 7379562406379015110684) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 1130534358286712852) (lf 5973401625) (lf 5973401625))) (node (node (lf 110511187370119) (lf 3375401) (lf 135255903092846) (lf 110511187370119)) (node (lf 57728185999397) (lf 15033720928) (lf 57728185999397) (lf 57728185999397)) (node (lf 4228309039) (lf 117658348077086) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 1130537659237564472) (lf 15101321375) (lf 15101321375))) (node (node (lf 10671480971) (lf 3440987) (lf 1153052359644790852) (lf 10671480971)) (node (lf 12819226791) (lf 105562780467216) (lf 12819226791) (lf 12819226791)) (node (lf 12101532535098123534404) (lf 117659287601196) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7986798663) (lf 6789149491433807593480) (lf 7986798663) (lf 7986798663))) (node (node (lf 87421443301511) (lf 810737553325326360) (lf 87421443301511) (lf 87421443301511)) (node (lf 103916265447589) (lf 8265006119719660945432) (lf 103916265447589) (lf 103916265447589)) (node (lf 1679505) (lf 8265042170506912530496) (lf 1679505) (lf 1679505)) (node (lf 202317723697256) (lf 1153003977508569102) (lf 202317723697256) (lf 202317723697256)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 101166210285606) (lf 9463472261)) (node (lf 303139) (lf 11678277678) (lf 303139) (lf 303139)) (node (lf 7084382990303170461848) (lf 123155772080156) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 123159866687640) (lf 13288824902) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 9597722763) (lf 3522869) (lf 1153049058962374692) (lf 9597722763)) (node (lf 12416524453) (lf 6420169578360718196752) (lf 12416524453) (lf 12416524453)) (node (lf 175926223028284) (lf 8855247895680004816936) (lf 175926223028284) (lf 175926223028284)) (node (lf 17248821465) (lf 1130537660177088582) (lf 17248821465) (lf 17248821465))) (node (node (lf 9731956873) (lf 3178857) (lf 1153049062452035672) (lf 9731956873)) (node (lf 12953444497) (lf 7895909108658213191704) (lf 12953444497) (lf 12953444497)) (node (lf 15638012101) (lf 7527172397661583638574) (lf 15638012101) (lf 15638012101)) (node (lf 57731139051561) (lf 1153030365385375752) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7896026202252887867526) (lf 810737553593761820) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772796967) (lf 6641539521041959993372) (lf 31339772796967) (lf 31339772796967)) (node (lf 942163) (lf 8855401037858544992332) (lf 942163) (lf 942163)) (node (lf 7986896947) (lf 9076545759876487626766) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1543626759) (lf 3440913) (lf 135252279214136) (lf 1543626759)) (node (lf 99517413531813) (lf 1080971125167358006) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548467) (lf 94568603549726) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 2097179) (lf 2056413) (lf 2056413))) (node (node (lf 42334217805837) (lf 3506497) (lf 1153056755678101542) (lf 42334217805837)) (node (lf 11745452171) (lf 8264852992934283558928) (lf 11745452171) (lf 11745452171)) (node (lf 1663171) (lf 8265060171711282511912) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 140753864188020) (lf 1990851) (lf 1990851))) (node (node (lf 29139004497941) (lf 3408249) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080969475363537040) (lf 7379454317788934766616) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 59928551710733) (lf 8265006135112823734324) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 8707529812508821061644) (lf 7449976939) (lf 7449976939))) (node (node (lf 10330573028832560988180) (lf 756694358199435294) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015777091735) (lf 6420241642551826022428) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426915254295) (lf 828747552714588168) (lf 65426915254295) (lf 65426915254295)) (node (lf 134706416615604) (lf 107762072190996) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 1122313) (lf 3359007) (lf 17181491270) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 1080973869248479299) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362575917) (lf 7527091324072197799966) (lf 4362575917) (lf 4362575917)) (node (lf 761933) (lf 828753601303609382) (lf 761933) (lf 761933))) (node (node (lf 7527046280383705464964) (lf 3457353) (lf 1153052358839484472) (lf 7527046280383705464964)) (node (lf 15906218149) (lf 7084333429808762830864) (lf 15906218149) (lf 15906218149)) (node (lf 14430052551) (lf 98967589650476) (lf 14430052551) (lf 14430052551)) (node (lf 15638241477) (lf 107761266884616) (lf 15638241477) (lf 15638241477))) (node (node (lf 810733705035423876) (lf 878294295977984016) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1482805) (lf 8264925054926368129048) (lf 1482805) (lf 1482805)) (node (lf 130305886822541) (lf 8265006136212335362102) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 9002839847275296391180) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7969822186296669536392) (lf 13087522846) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1515577) (lf 8855220867485170778140) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 972862741059141644) (lf 135804116066455) (lf 135804116066455)) (node (lf 1112522164304265398) (lf 9002902902068126203924) (lf 1112522164304265398) (lf 1112522164304265398)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7986815033) (lf 9003056024455457079316) (lf 77978150488493595035746308)) (node (lf 1286299) (lf 878301994170105896) (lf 1286299) (lf 1286299)) (node (lf 35737953558569) (lf 7527082315773431414812) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002144061472918) (lf 16845488142) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 22541666230281) (lf 3522847) (lf 135254426697816) (lf 22541666230281)) (node (lf 8486285992611741450374) (lf 963882481382768716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559221) (lf 8265006123018195828766) (lf 12953559221) (lf 12953559221)) (node (lf 14832738461) (lf 1044926383417786406) (lf 14832738461) (lf 14832738461))) (node (node (lf 17043571204103) (lf 3539277) (lf 8560181070686570725444) (lf 17043571204103)) (node (lf 25841409253391) (lf 7379508356586416799760) (lf 25841409253391) (lf 25841409253391)) (node (lf 1646665) (lf 100067101294636) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 130851011411976) (lf 16443547845) (lf 16443547845))) (node (node (lf 47832447000599) (lf 1080971122617221136) (lf 47832447000599) (lf 47832447000599)) (node (lf 64325255864357) (lf 7527082313574408159256) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827015) (lf 109963377180726) (lf 1827015) (lf 1827015)) (node (lf 7584210991) (lf 9076680866765797359628) (lf 7584210991) (lf 7584210991)))) (node (node (node (lf 1089541) (lf 210014103650366) (lf 91270471270436) (lf 1089541)) (node (lf 1302559) (lf 11543085091) (lf 1302559) (lf 1302559)) (node (lf 94298575369917379513745432) (lf 105563585773596) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 5973286937) (lf 1130522263792844822) (lf 5973286937) (lf 5973286937))) (node (node (lf 92919001391241) (lf 3457325) (lf 6789149506826970382372) (lf 92919001391241)) (node (lf 10920940896786378440712) (lf 16107724912) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 516127) (lf 7084324435803647606824) (lf 516127) (lf 516127)) (node (lf 1585320401457348696) (lf 1130522266879852612) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11745353871) (lf 3375457) (lf 9002983994349209714758) (lf 11745353871)) (node (lf 16040452239) (lf 8265060158517142978576) (lf 16040452239) (lf 16040452239)) (node (lf 13490512069) (lf 8264952088618760306734) (lf 13490512069) (lf 13490512069)) (node (lf 15638257863) (lf 8560117987306438590472) (lf 15638257863) (lf 15638257863))) (node (node (lf 118209782161559) (lf 963877532842246168) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702591025301) (lf 7896125281440327368728) (lf 134702591025301) (lf 134702591025301)) (node (lf 1843345) (lf 8855401031261475225664) (lf 1843345) (lf 1843345)) (node (lf 1974511) (lf 108861181181966) (lf 1974511) (lf 1974511)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 130853024677926) (lf 11074117765)) (node (lf 1368227) (lf 900827139937992756) (lf 1368227) (lf 1368227)) (node (lf 864792845361676440) (lf 7084306415907579953182) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 761939) (lf 15570526312) (lf 761939) (lf 761939))) (node (node (lf 1155085) (lf 3277113) (lf 8560118003799113007142) (lf 1155085)) (node (lf 12416524425) (lf 7526974222785304559632) (lf 12416524425) (lf 12416524425)) (node (lf 17248559295) (lf 8855256902879259574312) (lf 17248559295) (lf 17248559295)) (node (lf 1925349) (lf 1130537661385048152) (lf 1925349) (lf 1925349))) (node (node (lf 1187977) (lf 3211631) (lf 1153056759033544792) (lf 1187977)) (node (lf 16174653609) (lf 6641539518842936737816) (lf 16174653609) (lf 16174653609)) (node (lf 15638143177) (lf 8855446057362144362542) (lf 15638143177) (lf 15638143177)) (node (lf 108807456308923179341512744) (lf 1153040260990173192) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 31337759301653) (lf 900827138327379996) (lf 31337759301653) (lf 31337759301653)) (node (lf 65424633258007) (lf 8264852999531353325596) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973254165) (lf 131955757547606) (lf 5973254165) (lf 5973254165)) (node (lf 16577880243) (lf 8560262105793049591822) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4765048839) (lf 3162391) (lf 129755526299716) (lf 4765048839)) (node (lf 8412490009117514285188) (lf 918839888039215168) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564843) (lf 8264925058224903012382) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 1130504672546062372) (lf 1826971) (lf 1826971))) (node (node (lf 112711552835723) (lf 3227973) (lf 8560262128882793775160) (lf 112711552835723)) (node (lf 59926403915789) (lf 7379454313390888255504) (lf 59926403915789) (lf 59926403915789)) (node (lf 1026932878649893058) (lf 123156577386536) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852597349) (lf 6124958618387998687240) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321931657363) (lf 3219847) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187603) (lf 6420241640352802766872) (lf 3557187603) (lf 3557187603)) (node (lf 12249124504285601153036) (lf 8265060178308352278580) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129722662989) (lf 108861046964236) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 119307280507029) (lf 810737553727979550) (lf 119307280507029) (lf 119307280507029)) (node (lf 135801968418983) (lf 7527046286976412385308) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 1044920334828765192) (lf 135804250415315) (lf 135804250415315)) (node (lf 974951) (lf 130851816718356) (lf 974951) (lf 974951))))) (node (node (node (node (lf 1335429) (lf 7852466233) (lf 101165136543766) (lf 1335429)) (node (lf 1286173) (lf 900827139132686376) (lf 1286173) (lf 1286173)) (node (lf 3825655849) (lf 98966515908636) (lf 3825655849) (lf 3825655849)) (node (lf 729175) (lf 1130511268139532302) (lf 729175) (lf 729175))) (node (node (lf 79791760533807327459983364) (lf 3309861) (lf 135255500439656) (lf 79791760533807327459983364)) (node (lf 31338833174565) (lf 13691543628) (lf 31338833174565) (lf 31338833174565)) (node (lf 12685058205) (lf 8265042151815214858270) (lf 12685058205) (lf 12685058205)) (node (lf 794719) (lf 1130538757541249062) (lf 794719) (lf 794719))) (node (node (lf 9961448981879698046982) (lf 3473749) (lf 8707836088069808390212) (lf 9961448981879698046982)) (node (lf 61026049777679) (lf 7084369458605781860368) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333745223) (lf 105564659515436) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 6125057697579801018376) (lf 1892455) (lf 1892455))) (node (node (lf 84023517438318590189256710) (lf 13087408144) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337364) (lf 7084369463003828371480) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1826959) (lf 8265105215404137693238) (lf 1826959) (lf 1826959)) (node (lf 16175194287) (lf 8707836057283482812428) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 4630585349) (lf 17248813248) (lf 118758262374436) (lf 4630585349)) (node (lf 10551960982613777399822) (lf 810743601377476654) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288719529) (lf 7896125283639350624284) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973286937) (lf 16845684774) (lf 5973286937) (lf 5973286937))) (node (node (lf 7379382255801213173892) (lf 3457327) (lf 8707691955289546227748) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 6641512492847125954576) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819292335) (lf 7379481348182792060968) (lf 12819292335) (lf 12819292335)) (node (lf 193520556818520) (lf 1130537660042870852) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 1224988445433233416) (lf 3490145) (lf 1153049061244076102) (lf 1224988445433233416)) (node (lf 11745468585) (lf 123154966773776) (lf 11745468585) (lf 11745468585)) (node (lf 14564270279) (lf 8264961095818015064110) (lf 14564270279) (lf 14564270279)) (node (lf 16040911015) (lf 7969876220142187741192) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615985488007) (lf 13087473688) (lf 100615985488007) (lf 100615985488007)) (node (lf 6936804533563976614036) (lf 8855401009271242670104) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16175079629) (lf 131954281152576) (lf 16175079629) (lf 16175079629)) (node (lf 1974509) (lf 134149948997646) (lf 1974509) (lf 1974509)))) (node (node (node (lf 13221798021) (lf 3178761) (lf 107764488110136) (lf 13221798021)) (node (lf 29140078370853) (lf 12080144436) (lf 29140078370853) (lf 29140078370853)) (node (lf 499739) (lf 92369580261406) (lf 499739) (lf 499739)) (node (lf 778315) (lf 15973179502) (lf 778315) (lf 778315))) (node (node (lf 42334217674763) (lf 3506491) (lf 1153030367398641702) (lf 42334217674763)) (node (lf 8560118005452542083208) (lf 6198817656675055681552) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1153027620231151800) (lf 7896071247040891846696) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 1130537662458789992) (lf 1925351) (lf 1925351))) (node (node (lf 12013707411) (lf 3408241) (lf 9076897090125446414440) (lf 12013707411)) (node (lf 12953395345) (lf 8264852997332330070040) (lf 12953395345) (lf 12953395345)) (node (lf 8560262138234951729288) (lf 7379517383576880857140) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 1153051256106614792) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 48932092846103) (lf 963856087936163868) (lf 48932092846103) (lf 48932092846103)) (node (lf 93696104730989123407855638) (lf 6420223628153316507676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544200349672228290580) (lf 1130484879457419272) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 7852679221) (lf 1153040261392826382) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 13355786375) (lf 3473689) (lf 17181474884) (lf 13355786375)) (node (lf 30239724216359) (lf 12886237248) (lf 30239724216359) (lf 30239724216359)) (node (lf 1466523) (lf 7527082316872943042590) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 1130522264732368932) (lf 2056395) (lf 2056395))) (node (node (lf 112710479126669) (lf 3211591) (lf 1153040264211398712) (lf 112710479126669)) (node (lf 11068532865973856059404) (lf 6641602564839673528336) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1026932878448541828) (lf 95669054717996) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693637) (lf 1153002877594271752) (lf 7315693637) (lf 7315693637))) (node (node (lf 99516339658901) (lf 3408255) (lf 99516339658901) (lf 99516339658901)) (node (lf 92487031301390908245950482) (lf 7527046284777389129752) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 112713566560397) (lf 117659824472116) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429734148749317144652) (lf 130851279847436) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 101715094446217) (lf 900806791725080606) (lf 101715094446217) (lf 101715094446217)) (node (lf 135801968320663) (lf 94568469331996) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 1130537656016338952) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986896951) (lf 7969741118750436147220) (lf 7986896951) (lf 7986896951))))) (node (node (node (node (lf 1335431) (lf 1693418338862694456) (lf 135249997512726) (lf 1335431)) (node (lf 10478164998020038606860) (lf 11275624488) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362543157) (lf 7896026204447548293148) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348761) (lf 1130504671472320532) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 79791760605869320014209028) (lf 3260711) (lf 135255768875116) (lf 79791760605869320014209028)) (node (lf 57728185999399) (lf 14362632278) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362592303) (lf 8855355976573503766558) (lf 4362592303) (lf 4362592303)) (node (lf 778271) (lf 1130522266074546232) (lf 778271) (lf 778271))) (node (node (lf 96217938927759) (lf 3490135) (lf 9003056050843736145988) (lf 96217938927759)) (node (lf 11142328850567594852366) (lf 100065222246416) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933166948361) (lf 8265060173910305767468) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986864231) (lf 8707601867903835865096) (lf 7986864231) (lf 7986864231))) (node (node (lf 87421443301523) (lf 878294296514854936) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702591025331) (lf 100065759117336) (lf 134702591025331) (lf 134702591025331)) (node (lf 1679561) (lf 123157516910646) (lf 1679561) (lf 1679561)) (node (lf 1657386792662171752) (lf 6124994650483552600078) (lf 1657386792662171752) (lf 1657386792662171752)))) (node (node (node (lf 2483200005) (lf 3162371) (lf 134151425392676) (lf 2483200005)) (node (lf 999903581552459926) (lf 918829992434565166) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115288703129) (lf 8855401011470265925660) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622395033) (lf 13154607172) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 7379454317793767399556) (lf 3375413) (lf 8707836070477622345764) (lf 7379454317793767399556)) (node (lf 15637749927) (lf 83572547584016) (lf 15637749927) (lf 15637749927)) (node (lf 1441187619047702584) (lf 6715425583125804515368) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248821471) (lf 1130531063107223622) (lf 17248821471) (lf 17248821471))) (node (node (lf 149534722326536) (lf 3195235) (lf 8707908156658962727000) (lf 149534722326536)) (node (lf 12953444521) (lf 6641530511643681980440) (lf 12953444521) (lf 12953444521)) (node (lf 119310502125705) (lf 7896071250339426730030) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908841) (lf 7969885227341442498568) (lf 1908841) (lf 1908841))) (node (node (lf 6715326495144419672198) (lf 756694358065217564) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857884217955877012) (lf 6198817663272125448220) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1080987069563076752) (lf 8855446071655795523656) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 2105585) (lf 6789149494732342476814) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1543577607) (lf 3244303) (lf 129754720993336) (lf 1543577607)) (node (lf 88255274378863047984037892) (lf 900819985864613942) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 417835) (lf 7527046288075924013086) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 16509747227) (lf 1827037) (lf 1827037))) (node (node (lf 42334217707533) (lf 3408193) (lf 1153049059096592422) (lf 42334217707533)) (node (lf 11745468587) (lf 6715326490739862650896) (lf 11745468587) (lf 11745468587)) (node (lf 680003) (lf 8265042157312772997160) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 140754334613612) (lf 1990891) (lf 1990891))) (node (node (lf 7748434236364146507923) (lf 3539315) (lf 1153056760509939822) (lf 7748434236364146507923)) (node (lf 864786797510852752) (lf 6641584554839210524696) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 13758980235) (lf 7379562419573154644020) (lf 13758980235) (lf 13758980235)) (node (lf 1049465172316979368) (lf 78074720927756) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 48932092846089) (lf 10940022812) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107957911) (lf 8264898035527627112476) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 738675560167014408) (lf 1761367) (lf 1761367)) (node (lf 16443654372) (lf 90169885884436) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 11208417415) (lf 3473693) (lf 130855172161606) (lf 11208417415)) (node (lf 88859811120685952419553314) (lf 963880277192015939) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 9224227824150015983770) (lf 98966650126366) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 794717) (lf 1130537657895387172) (lf 794717) (lf 794717))) (node (node (lf 112711552966797) (lf 3342663) (lf 1153049060304551992) (lf 112711552966797)) (node (lf 15906218155) (lf 8264916043329066860560) (lf 15906218155) (lf 15906218155)) (node (lf 12027736542807803314182) (lf 7896017206044386557996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6778560549) (lf 90169080578056) (lf 6778560549) (lf 6778560549))) (node (node (lf 810733705035423890) (lf 3539327) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12282388627) (lf 94568200896536) (lf 12282388627) (lf 12282388627)) (node (lf 15906611405) (lf 7379562420672666271798) (lf 15906611405) (lf 15906611405)) (node (lf 1080994218402152620) (lf 7231871351402665394188) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 828746454143238280) (lf 1080971123556745246) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076626847213796245654) (lf 7527055294175667142684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 9395462156) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805928128694) (lf 8560172037099036901396) (lf 135805928128694) (lf 135805928128694))))) (node (node (node (node (lf 1597579) (lf 2056427) (lf 9076770944255903072278) (lf 1597579)) (node (lf 990878240020267148) (lf 810742501865848876) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35737953443865) (lf 7527136358968959959068) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288969) (lf 1130537656821645332) (lf 6510288969) (lf 6510288969))) (node (node (lf 84122371432581) (lf 3457321) (lf 17181818990) (lf 84122371432581)) (node (lf 57727112224777) (lf 15033172035) (lf 57727112224777) (lf 57727112224777)) (node (lf 4228309023) (lf 123155906297886) (lf 4228309023) (lf 4228309023)) (node (lf 1827031) (lf 1130538758749208632) (lf 1827031) (lf 1827031))) (node (node (lf 11745222795) (lf 3473755) (lf 1153055658179723332) (lf 11745222795)) (node (lf 11745419407) (lf 7527172381168909221904) (lf 11745419407) (lf 11745419407)) (node (lf 12101460469257547055112) (lf 8855446056262632734764) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7986798631) (lf 8560036922513145774088) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615985504407) (lf 878301993096364056) (lf 100615985504407) (lf 100615985504407)) (node (lf 103916265447573) (lf 8855301930079440338968) (lf 103916265447573) (lf 103916265447573)) (node (lf 1843401) (lf 109964048269376) (lf 1843401) (lf 1843401)) (node (lf 16175194349) (lf 90169483231246) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 10000343173) (lf 3227907) (lf 108862791794726) (lf 10000343173)) (node (lf 319523) (lf 11677491246) (lf 319523) (lf 319523)) (node (lf 864792845495992488) (lf 131951865233436) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311374549144) (lf 16845946950) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 11476770955) (lf 3359031) (lf 1153051257985663012) (lf 11476770955)) (node (lf 11342749833) (lf 6641530507245635469328) (lf 11342749833) (lf 11342749833)) (node (lf 175926223028280) (lf 98967321215016) (lf 175926223028280) (lf 175926223028280)) (node (lf 1153045214564942040) (lf 1130538759688732742) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1187983) (lf 3211625) (lf 9003074076237361938520) (lf 1187983)) (node (lf 16174817455) (lf 8264843990133075312664) (lf 16174817455) (lf 16174817455)) (node (lf 13490495625) (lf 109962840309806) (lf 13490495625) (lf 13490495625)) (node (lf 7584161865) (lf 8560262102494514708488) (lf 7584161865) (lf 7584161865))) (node (node (lf 7896026205551489900678) (lf 819740898585133084) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772698647) (lf 6715326497336932417564) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 117661435084876) (lf 16309215443) (lf 16309215443)) (node (lf 13651122103080490516530) (lf 7969822180245194080270) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 2617368583) (lf 3457297) (lf 17181376568) (lf 2617368583)) (node (lf 99517145063557) (lf 12215148598) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548459) (lf 7084333437505344225310) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 2097307) (lf 1810587) (lf 1810587))) (node (node (lf 86321394720907) (lf 3522881) (lf 7969876246530466807864) (lf 86321394720907)) (node (lf 15772016811) (lf 8855148803294062952464) (lf 15772016811) (lf 15772016811)) (node (lf 1728707) (lf 112161460944936) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 140754334679156) (lf 1990819) (lf 1990819))) (node (node (lf 1946361877) (lf 3424633) (lf 1946361877) (lf 1946361877)) (node (lf 1080969475363504272) (lf 7895963151853741735960) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 59928551661581) (lf 8855301945472603127860) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 90169349013516) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330573028832560988168) (lf 878294296917508126) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107859607) (lf 6641602571436743295004) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 1130504670667014152) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706416615604) (lf 108861583835156) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 13745036271623) (lf 3408159) (lf 127557845188696) (lf 13745036271623)) (node (lf 100617059377319) (lf 13422362659) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362575901) (lf 8264961087021922041886) (lf 4362575901) (lf 4362575901)) (node (lf 761885) (lf 1130504672680280102) (lf 761885) (lf 761885))) (node (node (lf 7527046286980976582794) (lf 3375437) (lf 9076897063737167347768) (lf 7527046286980976582794)) (node (lf 12684992653) (lf 8264925050528321617936) (lf 12684992653) (lf 12684992653)) (node (lf 13490512007) (lf 7084369473998944649260) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 108860778528776) (lf 15638241445) (lf 15638241445))) (node (node (lf 1237015) (lf 783705504496336912) (lf 1237015) (lf 1237015)) (node (lf 31339638579237) (lf 95667712540696) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854107422429315212) (lf 8855301946572114755638) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994217999302828) (lf 1153022669072302092) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 972878684850667656) (lf 774711505823563816) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35737953558581) (lf 95667980976156) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571270) (lf 1130522263121756172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913385) (lf 8560262109091584475156) (lf 7986913385) (lf 7986913385)))))) (node (node (node (node (node (lf 1106053) (lf 7986683961) (lf 1153049057888632852) (lf 1106053)) (node (lf 1302683) (lf 864783498371137576) (lf 1302683) (lf 1302683)) (node (lf 35737953558553) (lf 7896017197248293535772) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 1130493675953225742) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 40133852274697) (lf 3178789) (lf 17181638744) (lf 40133852274697)) (node (lf 8486322021408760414342) (lf 963882483530252364) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953559213) (lf 8855301933377975222302) (lf 12953559213) (lf 12953559213)) (node (lf 123160135041180) (lf 1130531060959739942) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 25840603766799) (lf 3375445) (lf 8707755023276515573828) (lf 25840603766799)) (node (lf 61026049810471) (lf 7527082309176361648144) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933166964805) (lf 7527136367765052981292) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 134149546344456) (lf 16443547813) (lf 16443547813))) (node (node (lf 30238650327059) (lf 9663963152) (lf 30238650327059) (lf 30238650327059)) (node (lf 64325255864341) (lf 7896017195049270280216) (lf 64325255864341) (lf 64325255864341)) (node (lf 1958087) (lf 7896125297933001785398) (lf 1958087) (lf 1958087)) (node (lf 7449960495) (lf 7969885229540465754124) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 872488965) (lf 141303419248833) (lf 101166076067876) (lf 872488965)) (node (lf 10551816850382935736334) (lf 11544059948) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115288719541) (lf 7527172387765978988572) (lf 106115288719541) (lf 106115288719541)) (node (lf 729113) (lf 11007123492) (lf 729113) (lf 729113))) (node (node (lf 110511187435657) (lf 3506477) (lf 8560036937906308562980) (lf 110511187435657)) (node (lf 10920940896786378424328) (lf 5756068777307456864272) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12953575607) (lf 8264916056523206393896) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348696) (lf 1130531062973005892) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 6420178585566483398790) (lf 3408225) (lf 1153040265150922822) (lf 6420178585566483398790)) (node (lf 96218744414351) (lf 112159850332176) (lf 96218744414351) (lf 96218744414351)) (node (lf 119310502125765) (lf 98967723868206) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 8707691939896383438856) (lf 15638257831) (lf 15638257831))) (node (node (lf 100615985488019) (lf 1080971123154092056) (lf 100615985488019) (lf 100615985488019)) (node (lf 103915996881045) (lf 8855355973274968883224) (lf 103915996881045) (lf 103915996881045)) (node (lf 1974417) (lf 117660629778496) (lf 1974417) (lf 1974417)) (node (lf 16175177961) (lf 118756785979406) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 134151559610406) (lf 13221601413)) (node (lf 1400995) (lf 918833290969448500) (lf 1400995) (lf 1400995)) (node (lf 516157) (lf 7379454321087469649950) (lf 516157) (lf 516157)) (node (lf 761931) (lf 16846225512) (lf 761931) (lf 761931))) (node (node (lf 24740152582155) (lf 3359035) (lf 8707691956389057855526) (lf 24740152582155)) (node (lf 15637881001) (lf 8264843985735028801552) (lf 15637881001) (lf 15637881001)) (node (lf 12953559225) (lf 100066832859176) (lf 12953559225) (lf 12953559225)) (node (lf 1990885) (lf 1130538760896692312) (lf 1990885) (lf 1990885))) (node (node (lf 1543675923) (lf 3285391) (lf 9003074085033454960744) (lf 1543675923)) (node (lf 12953428113) (lf 7084261376612771282968) (lf 12953428113) (lf 12953428113)) (node (lf 14564270217) (lf 123156980039726) (lf 14564270217) (lf 14564270217)) (node (lf 128108608430249) (lf 8707908112678497615880) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 48929945346069) (lf 918823944650850332) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424633159703) (lf 8855148809891132719132) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852466197) (lf 131956428636256) (lf 7852466197) (lf 7852466197)) (node (lf 16309182643) (lf 8707836058382994440206) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 9597689991) (lf 3211543) (lf 130855037943876) (lf 9597689991)) (node (lf 8412526037914533249156) (lf 963877535526600768) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564827) (lf 95668115193886) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 1130511269615927332) (lf 1728715) (lf 1728715))) (node (node (lf 86321394720901) (lf 3293509) (lf 8707836081472738623544) (lf 86321394720901)) (node (lf 11068316684945203691532) (lf 8264898028930557345808) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 918844288368394372) (lf 131952670539816) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047258181) (lf 8559928836122088685576) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516071190675) (lf 3416479) (lf 99516071190675) (lf 99516071190675)) (node (lf 7717953587) (lf 6641602569237720039448) (lf 7717953587) (lf 7717953587)) (node (lf 12249124504285601103884) (lf 8855355988668131672116) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129722662957) (lf 118756651761676) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 101715094462601) (lf 878301993499017246) (lf 101715094462601) (lf 101715094462601)) (node (lf 135801968418967) (lf 7895981168451274506268) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748119) (lf 1130531058946473992) (lf 119311441748119) (lf 119311441748119)) (node (lf 974935) (lf 134150351650836) (lf 974935) (lf 974935))))) (node (node (node (node (lf 1597573) (lf 7047159865) (lf 108861718052886) (lf 1597573)) (node (lf 10478020865789331144716) (lf 918826693899681832) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 3825655833) (lf 7084369465202851627036) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 1130512367651176462) (lf 5973401625) (lf 5973401625))) (node (node (lf 79791760605864921497911300) (lf 3162407) (lf 17181769832) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 13690830915) (lf 22542605918217) (lf 22542605918217)) (node (lf 12684992669) (lf 109961766567966) (lf 12684992669) (lf 12684992669)) (node (lf 6510338079) (lf 140754334040102) (lf 6510338079) (lf 6510338079))) (node (node (lf 87420906365067) (lf 3539285) (lf 9076770969544670511172) (lf 87420906365067)) (node (lf 11142112669538808283150) (lf 7379517363785671557136) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933166964745) (lf 7527172396562072010796) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944167) (lf 6789140484234552836104) (lf 7449944167) (lf 7449944167))) (node (node (lf 84023517546408279848181778) (lf 734172511369134104) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 93091568025198314593222676) (lf 7527091320773662916632) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1958031) (lf 8855401025763917086774) (lf 1958031) (lf 1958031)) (node (lf 1080995317913796782) (lf 1153055654421626892) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 1409392645) (lf 141303352131776) (lf 127554355527716) (lf 1409392645)) (node (lf 105014031999119) (lf 878300895061114926) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115288719513) (lf 8265060165114212745244) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622509769) (lf 12349300792) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 7379454313395251101828) (lf 3506479) (lf 9002839860469435924516) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 7084234350616960499728) (lf 128104447402149) (lf 128104447402149)) (node (lf 12819292319) (lf 8264925063722461151272) (lf 12819292319) (lf 12819292319)) (node (lf 193520556802136) (lf 1130538759554515012) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 1224988445433233416) (lf 3514795) (lf 1153051260267364422) (lf 1224988445433233416)) (node (lf 12953444525) (lf 131951059927056) (lf 12953444525) (lf 12953444525)) (node (lf 15638012103) (lf 100067235512366) (lf 15638012103) (lf 15638012103)) (node (lf 16577781959) (lf 8560172030501967134728) (lf 16577781959) (lf 16577781959))) (node (node (lf 118208171532423) (lf 734173611149213724) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857885867424759972) (lf 117657945423896) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174915729) (lf 8265060189303468556360) (lf 16174915729) (lf 16174915729)) (node (lf 17248952553) (lf 135249460641806) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 7231862348606289805445) (lf 3211529) (lf 108863999754296) (lf 7231862348606289805445)) (node (lf 55528894308389) (lf 13087703092) (lf 55528894308389) (lf 55528894308389)) (node (lf 516147) (lf 6420241643651337650206) (lf 516147) (lf 516147)) (node (lf 778267) (lf 16846274670) (lf 778267) (lf 778267))) (node (node (lf 24740152582149) (lf 3522875) (lf 9002983976757023670310) (lf 24740152582149)) (node (lf 1400875) (lf 6346391609265000529936) (lf 1400875) (lf 1400875)) (node (lf 565315) (lf 8265006128515753967656) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 140754334580840) (lf 1990887) (lf 1990887))) (node (node (lf 14161191059) (lf 3457393) (lf 1153055660595642472) (lf 14161191059)) (node (lf 16174817449) (lf 8855148807692109463576) (lf 16174817449) (lf 16174817449)) (node (lf 1663051) (lf 8264961099116549947444) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 1153052355618258952) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 31337759285257) (lf 1008892084880957468) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104703966975552176150) (lf 6641584557038233780252) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12544308438262711205908) (lf 1130485978969063432) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 7852679221) (lf 9076842997451894620174) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 10134610055) (lf 3375389) (lf 118760544075846) (lf 10134610055)) (node (lf 25841275035655) (lf 12885450816) (lf 25841275035655) (lf 25841275035655)) (node (lf 2056371) (lf 7896017198347805163550) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 1044925283906158628) (lf 1663131) (lf 1663131))) (node (node (lf 95118293049477) (lf 3227975) (lf 8707908139066776682552) (lf 95118293049477)) (node (lf 11068532865973856010252) (lf 7084324422609508073488) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1630279) (lf 7084360466799689891884) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 82472499068936) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516071190661) (lf 3441023) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282405043) (lf 7895981166252251250712) (lf 12282405043) (lf 12282405043)) (node (lf 14832738501) (lf 8855446060660679245876) (lf 14832738501) (lf 14832738501)) (node (lf 130307900154029) (lf 134149814779916) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 119307280490633) (lf 918841536971112478) (lf 119307280490633) (lf 119307280490633)) (node (lf 7010591510958326464662) (lf 6715398554930970476572) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 1130538755527983112) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 1153022669609173012) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1597575) (lf 1693418338057388088) (lf 17181098006) (lf 1597575)) (node (lf 85837127663780156267462668) (lf 13087604776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 31339638497305) (lf 8264961085922410414108) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973401673) (lf 1130512368053829652) (lf 5973401673) (lf 5973401673))) (node (node (lf 84122371432583) (lf 3309863) (lf 17181802604) (lf 84122371432583)) (node (lf 57727112241161) (lf 14362001475) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362592287) (lf 112160789856286) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 1044936279022436408) (lf 15101321431) (lf 15101321431))) (node (node (lf 10671497359) (lf 3359067) (lf 1153049061109858372) (lf 10671497359)) (node (lf 11142328850567594819598) (lf 7379562399781945344016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 57729259970569) (lf 112161729380396) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 9002749773083725561864) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615582834835) (lf 774708756306296856) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702322573477) (lf 7527136356769936703512) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843405) (lf 131953610063926) (lf 1843405) (lf 1843405)) (node (lf 202317723713644) (lf 6789077437138304417806) (lf 202317723713644) (lf 202317723713644)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 135250937036836) (lf 4630683653)) (node (lf 999903581552459918) (lf 963877534318641198) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 101716973658265) (lf 117658213859356) (lf 101716973658265) (lf 101716973658265)) (node (lf 123159866687688) (lf 16845930564) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 1138699) (lf 3391797) (lf 8707908128071660404772) (lf 1138699)) (node (lf 101716168335497) (lf 5829873768000938803216) (lf 101716168335497) (lf 101716168335497)) (node (lf 1441187619047702584) (lf 7084360464600666636328) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305049) (lf 1130533262130511942) (lf 15101305049) (lf 15101305049))) (node (node (lf 79724190736521) (lf 3309923) (lf 9003056061838852423768) (lf 79724190736521)) (node (lf 11745435793) (lf 7084252369413516525592) (lf 11745435793) (lf 11745435793)) (node (lf 128106595147913) (lf 8265006131814288850990) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274537) (lf 8560181037701221892104) (lf 7047274537) (lf 7047274537))) (node (node (lf 7895918115861830975622) (lf 783715955829489692) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424645268) (lf 6346391615862070296604) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 123158724870216) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 8560036925811680657422) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2617319431) (lf 3375377) (lf 130854232637496) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 963870381587324982) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11584834534455200006170) (lf 8264916051025648255006) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810643) (lf 16510050422) (lf 1810643) (lf 1810643))) (node (node (lf 24740957888517) (lf 3440961) (lf 1153051258119880742) (lf 24740957888517)) (node (lf 11611234443) (lf 7084261372214724771856) (lf 11611234443) (lf 11611234443)) (node (lf 1614019) (lf 8855337967672552390696) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1130537662861443182) (lf 1925315) (lf 1925315))) (node (node (lf 1220629) (lf 3252619) (lf 1153056760912593012) (lf 1220629)) (node (lf 1080969475363537064) (lf 6715371531134182948888) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 1663115) (lf 7527136372163099492404) (lf 1663115) (lf 1663115)) (node (lf 1080992019110232232) (lf 81373255860236) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10330428896601853558792) (lf 10469531676) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135802102669491) (lf 8855193845887406506012) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254343) (lf 747682759421771784) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706416615604) (lf 91269397528596) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 13355901063) (lf 3490077) (lf 134153707094086) (lf 13355901063)) (node (lf 88859811084653856798556166) (lf 963880284506996808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1548349) (lf 7084369466302363254814) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 1130538757407031332) (lf 6510321741) (lf 6510321741))) (node (node (lf 6346382602072256233604) (lf 3375433) (lf 9003074058645175894072) (lf 6346382602072256233604)) (node (lf 12684992677) (lf 8855211853688846254096) (lf 12684992677) (lf 12684992677)) (node (lf 98531217821732469624815622) (lf 8264952087519248678956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 91268592222216) (lf 15906709733) (lf 15906709733))) (node (node (lf 810731505810817156) (lf 684626312694005776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16308953267) (lf 7084333434206809341976) (lf 16308953267) (lf 16308953267)) (node (lf 15906480269) (lf 7527136373262611120182) (lf 15906480269) (lf 15906480269)) (node (lf 8855504637150434525356) (lf 7969741114352389636108) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 972861642219094152) (lf 10940039198) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653869361651826838) (lf 7895990175650529263644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 1130494775330652172) (lf 135804116164759) (lf 135804116164759)) (node (lf 1112522164304265398) (lf 7969885233938512265236) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1335443) (lf 210014640652382) (lf 1153040261929697302) (lf 1335443)) (node (lf 990895282651873428) (lf 864785697394393132) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362543145) (lf 7896071240443822080028) (lf 4362543145) (lf 4362543145)) (node (lf 794713) (lf 140754333892628) (lf 794713) (lf 794713))) (node (node (lf 92919001325701) (lf 3326251) (lf 135256305746036) (lf 92919001325701)) (node (lf 57728185999369) (lf 15033983072) (lf 57728185999369) (lf 57728185999369)) (node (lf 516151) (lf 131951999451166) (lf 516151) (lf 516151)) (node (lf 14967038111) (lf 140749836845083) (lf 14967038111) (lf 14967038111))) (node (node (lf 96217938911367) (lf 3490139) (lf 1153056757691367492) (lf 96217938911367)) (node (lf 16040452263) (lf 8265042144118633463824) (lf 16040452263) (lf 16040452263)) (node (lf 99135754527523827993837576) (lf 123156845821996) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 6912794663) (lf 8707610875103090622472) (lf 6912794663) (lf 6912794663))) (node (node (lf 118208171548823) (lf 900803493190197272) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702859493557) (lf 105563317338136) (lf 134702859493557) (lf 134702859493557)) (node (lf 1974473) (lf 7896125303430559924288) (lf 1974473) (lf 1974473)) (node (lf 141303419363561) (lf 91268994875406) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 11074084997) (lf 3260675) (lf 118758396592166) (lf 11074084997)) (node (lf 352291) (lf 13087653934) (lf 352291) (lf 352291)) (node (lf 864792845495992472) (lf 6346436652957855711262) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1008925627905540248) (lf 14496235547) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 13624254603) (lf 3408183) (lf 1153055656032239652) (lf 13624254603)) (node (lf 15637749925) (lf 6715317483540607893520) (lf 15637749925) (lf 15637749925)) (node (lf 175926223011896) (lf 7084369471799921393704) (lf 175926223011896) (lf 175926223011896)) (node (lf 843877) (lf 140754334302278) (lf 843877) (lf 843877))) (node (node (lf 9731940489) (lf 3309929) (lf 1153051261475323992) (lf 9731940489)) (node (lf 16174669969) (lf 85772107743256) (lf 16174669969) (lf 16174669969)) (node (lf 128107668906181) (lf 7896125293534955274286) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584161833) (lf 8707836055084459556872) (lf 7584161833) (lf 7584161833))) (node (node (lf 7896026205551422750854) (lf 864780749122306076) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424767508519) (lf 7084261378811794538524) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 123158993305676) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 8560117990604973473806) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4764852231) (lf 3490065) (lf 108864805060676) (lf 4764852231)) (node (lf 99517413499013) (lf 12214362166) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548443) (lf 7379481342685233922078) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 2097403) (lf 1827027) (lf 1827027))) (node (node (lf 95117487743115) (lf 3547567) (lf 1153029269094957112) (lf 95117487743115)) (node (lf 8633859947400709554314) (lf 86871082516496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167980613) (lf 8265105207707556298792) (lf 5167980613) (lf 5167980613)) (node (lf 8929278100447367282850) (lf 140754334695542) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3556974613) (lf 3449251) (lf 3556974613) (lf 3556974613)) (node (lf 1080969475229286544) (lf 8264898033328603856920) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 12249124504285601153092) (lf 105565196386356) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9224444023324234301610) (lf 91268860657676) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10330573028832560971784) (lf 774708756708950046) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135802102669479) (lf 6715389547731715719196) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 1130511267736879112) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443539636) (lf 118757188632596) (lf 16443539636) (lf 16443539636)))) (node (node (node (lf 22541129293831) (lf 3440927) (lf 129756868477016) (lf 22541129293831)) (node (lf 100617059360903) (lf 13423108168) (lf 100617059360903) (lf 100617059360903)) (node (lf 4094074925) (lf 100066161770526) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 1130511269750145062) (lf 6241755165) (lf 6241755165))) (node (node (lf 7527046286980976582788) (lf 3391821) (lf 1153055657374416952) (lf 7527046286980976582788)) (node (lf 15906218125) (lf 95667175669776) (lf 15906218125) (lf 15906218125)) (node (lf 15503909063) (lf 7379517379178834346028) (lf 15503909063) (lf 15503909063)) (node (lf 16443613413) (lf 118756383326216) (lf 16443613413) (lf 16443613413))) (node (node (lf 17044108140563) (lf 900799095143686160) (lf 17044108140563) (lf 17044108140563)) (node (lf 29140480991253) (lf 6715425574329711493144) (lf 29140480991253) (lf 29140480991253)) (node (lf 1663175) (lf 105565330604086) (lf 1663175) (lf 1663175)) (node (lf 1957999) (lf 7305793435686459179020) (lf 1957999) (lf 1957999))) (node (node (lf 972878684850651272) (lf 783718705078321192) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 31339772813353) (lf 6715425576528734748700) (lf 31339772813353) (lf 31339772813353)) (node (lf 8191327264458147414166) (lf 1130531059214909452) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913369) (lf 8707836061681529323540) (lf 7986913369) (lf 7986913369)))))))
set_option maxRecDepth 524288 in
private def p35842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfde397806d0a050fd61fa846307ed4a1601d81370ff1482637c875492af08ec9044893912621564ab8854a5071b6c36792818bde140a93fc00b000e06d293ec007036d49ee11e829304ee489c0485279847a051c0e283bd04f249de0c888950a97251c43443b78a9602ca1d9c3b708b60eca93ac69d09f617f28e9c07923a549ce29d86fb0e9d49c66af926f88f211ec67d41bd837a3f640e89050837b073c0ea8fde837306f400981b8a4db49b4937902f0532414a937c29d053e409a936cf011df20a6c77a526ba14240e41c48feaa4d3090c0228260a4cf125c3479204a4cb105c1ff84111719498e211841f17011f7e3ef8fdf20a2071480847df8fbe3f640e68fd28fbf074c0e3900c8fb31f7c36387d88efb006407191988ef31df43628778914b254445248a991be22a2930c2d10629497e3848268a4bb02ec07b525b8f7e1f5a11bc45f08b21a6c11b52598236008a144c4af09620a2292bc4ad07dd49560a581b6a4a71b0c928c6c50f1d461e8c3831484ab08ec01882e504a9493e0a58176a49b02ec09347f9817603ea3fac7f50d9e1fe28d4c207235219c2925c24524931cc4144524792ea233e22b88df119d49161e6924392de23064af88c0a3af12c48eb52418fe61fc41f685fea47f0f842ff4221840a088291ec4a90f1d48ee05d80f8a473091c16b8022a43f016490f5237898620c2475c3bf04f120de426883711d613d291ac0150dbd450638f84f589a213d2272c4d709c943f6191878ea1d743f4405880921d543f687e880f228148ce0f68444a463134403284f6a45f0dbc23a522d90021ffc872522b848a1cb436f522984f2489e447884ca44b054c2f385c0a40f019c90352238fa62c2a444c88912ca213a910c88f1275487e26884f5011e48764758963109925a64b4896b120d242e4af890aa437135c2a09219808213aa90bc6df10361f0c33852158e421d42909c40f084235d2908c005110e258c41a495d892a12da422c84512b9138626784e089e31344278520f92c623aa906c23b04a9482e03480ac95d31d0c574520987061ba401a8256a40f0b54060812681ff052c0b940fd81fa002407f5193895e464a902c5670d51480e101849d030208aa900c7e7103d191e35585678976158e496892f11b508d610382348583158c323856682f719d430e86a482eb05d4005817a816b090c01f870707460b0413340b3816a001c05951ff80d202ca8fbc04b09cd20ee2df85890bfd20e6002883b107115ae05f856b01f547ce355903d904a3efe8b9892490d7257c43540818df6139203ec05500ae0164029805100fa3e94807903d063a09148fd907101021cc483c8805209e0ac41ee8280810347ec838824523ee0a2482783ed100a41e203fc6e904a901f602a805300fa16247c9407d80fe01f4040805700a601448f9873323ca47dc7df858923f647fc7d44fbf8e6647dc8f2831d1f7e47fe7d3880f1f4147de12291fea3cb13648f24fbf848a1ccc18e8fa90a5e0ad47df91f6a3ff0ac41ee82869f7f3efc14351fd8bda140a8fdc2450e4e0ad4142432781820c9c09351f986ee11d28fbc4d90a5e1c9428151f586de0fc27e7c04b02ed3f2e170835a9f8b052c0dd4fbd9f7a3f3c7e5880f1f813efe0d28b5a9f7b3efc7e288051f793efe40388031f7d23164a388c4a3e716247cf51f18ade19c28f7c4d709da1654275486392ca218a4a1c963128516162bf85850bea19c28f6c709009a13a2473c92311cd46463d99190a3d7259444451e9867216d28f3c3fd16a947962f7852d0a05478e0a684748187082c06151d986360c6423a484b910a1aac425893090f7476443d51e18e620a1a8efc245051147760a881b4a3b7052c0da51678d06459a8ecc96b1249475e3508207024a08da8e6c2052399475612287330511472e10291ca9283255c4a048bb909622ea471c96511c5474e3998286922325ac48851d190e2249a451c967114524564978914a39f211448951cd8d0a472e2448220a2d31a148b451c99172257c43951c791c6259449e51c5929e1e5a8e1c7230e9d470636187f28eb31d64404880b20a11d66829880d20f91d5e3ab86c30eb146fe82c9083101e422a8dec7290fe546ee3cc894f92d225ac4a54847908e253a8dcc3f9236f11ac19551b581e208828d9c247049211d28d8c7ff0ffa41f28d7c291206d46b646a887192ce21c242fc8db02622126424885ea357047c11b51a982a608d245bc967116d469e26d84dd0ce146962dc85e0a34703cc12f8300a3430dbc8cfc2d5091611d28cec48d233705b410f5199844208742468176a32f0d8c1e65195886207f28c9c207033a08d28c8c2c706b9463e38284eaa31b221c447c963111d462e8b584bca31325d425b88dd90962372499c83712661b028c3d183104946160d081fca30725c4456c951115922ae4b588aaa303052c011517f840e08da8bec25d059945ee1018497097608b48bcc8d322ef25ac43d517592e6220e4978882a2e725ac4b4517188b60fc28b7c6c11276258c499516d897645ae4b4896b11a545a610280f522cf123c1105165892a458e23e82010976034446d821522c3212443b515f826212fe438896710b1087e102821e897b12fc22384bca2bb080433c847d0425456e101868f092e08aa357c0a903fd1ab635786430d59456620384930979) (ReplayFast.packedGroup 6 0xec984532da41e4502995c18509ed20f641e810aa653010437d84e8a64f01ac15980aea64b122410f5323895608c2990c4af04614c7e1b88154a63b1e7c3a7531b857201ac05752d78e464b5a98cc685043920f642a883ca62f0acc03591bea62b1a6c11953118f621d5a985c06d12cd4b8637d92ca8aab15540614e699cd239ac33851b9895a46e296ac6a104654aae3738744a54f4a6c9575201a402450293dc70109d149de0a591b4a483037401146b38d6619c2916c69b22fd48a6341821ca40323d444c8276a37f0c7c3968284a36b06dc0dd91ab895e4666350917e92d71ccc28149678e4a140a4b2c0652555258e37f877292bf1cc4920495580ea4c42143c2b1050d254602b927a928f0a4c9144939840a466249bc717254d24be03292768eb31d648df492d80764c2a491c72125c1248603292d4923f1ff4916407f847601fa48ec6912401084e1008212844f080c113422d840608b248dc6852369094e11d825284b308ec12c42518476094212bc23b04ad08561008214842f080410b420f8402083a108c201042108ae101822a8453080c114427b847a09ea139c23d04e513de26884f684ef08f413b4275847a09d246fc4b1235513e626884f8910b237c442487991be21e2430c8df10c1232649788c891a324bc49642d391a20b4a421c8d11085214e46888529083248c42048f3924623ca481c951120523ee4a888fa913b254444e485d92a2217247cc95f11f122e64af88b89167259c459489f92ce227a47fc96711fd232e4b588ca917b25ac45e483f928e20fa1b6c96506d920d64b188348f7b25543de46c192721b0248cc9370d81194e4908652922f246c32948cd923a194a465c9170ca5232648f8652916724643294457919a115a458c8cb08ad227e464845686db22c41b6483f91660db2169c89f05a5001641f8004907b20f40024835906a0012420c8410009210e4218004a5271bfc94952bf80be4afa941c07725054abe03292ae87ef13641fb52bb8a1e4aea144c2450511497e121925e84ab1bbc12a522589ba48928a0c0652281255e14d8956a3ef135c8fb408189ae02028f2c07723c90c9e0388326a2cf08148b341558412055216fc24705bd0a16122828485070914141421b840a086a10ec2050439088e102822284d3090c13442678486099a131c24304c5099612182648503091414044e789ae139a276c4d709d91d7e40e875e8a071364281437984920de22e0c4dd0b81098612182608467081c1194239840e08e2118c207046113a626b84e887db01d41f652e38e5e4b8a8fdc07123f5475603c91d4a3db135c8f6531388d611941f85311848a0a040d88126a61f008c3688284a61b0654011530b858a4c2609f80aaa3ff079c16291fea60f01ac12282b3063a0a12982c7050c094c0e09d929e8a6b14d426c85ed07ed15ee380857aa34312b48d0487790ee115c49788cca6030dec0bb489991a22262962c29525894bfe32b85fca50f0f4c23a5221a4421d128f9c0410a824a1a8f0c68d23e50fb612283ed23c14bf641c88eca5f7199c30352f9848a0f7c3988282850f0914143828507a647623bec6850ef94bde493890992ce2422972c2b125c94bd68d684b4a5cf134497351d3848a01e439982b123a60a141e991d9073e1f62979c23d061a09da13cc23d04f14b1611e871325894bc615883dd08854a9e11e92bf061a4a9a41bc711106d4bbe095808ea49301d412283ed24914bb638884f4a5cb091497252eb8052074404852e9823a008a973c5d909ed244e2ef86531226257c48d52e587ba474a96dc147038e064290cc1ed25b517e62fc92188a6701dc29952e389b201dc2fd8502a4f3018493c52e185924b7e3d18752a4ef0f1c2ee9277255d4b760f792db807a02c2956c6fb255913ae26b804709d5231e4b588c708ad4b660e0863ca5671c9495952d78f7e1fc2964d2c9257d13ce26884f2a5ab0ef495752d383de4b4601e80aca547019495192aea59f09148e952cd83c202c2960c06525814a8e9518898a597135c27552c98216215447752c78cce19842fe52b58e4e0ae42a192b490cb258c43252c5877a09e22bdc4d7008e15ea961c3030f150e4e1ce839308e94b06950929b01294a9602c92a50121025611e8094a503051c0c845338e4a13642999280a3f70c748fd529ba53623ca2bdc57b09d14ace37d92b2a43317cc338486990d2251c90c51fd89b21c8c29991fca57f1c5c27a52bd834a07f295dc05925410fae1f283eb08e94ae62948752926b259449a86c0a56f091414352b58df61d52475c3a50fb51dde11e8057012b1c7447540938eba1dda000c09300020252959c5290e9d3f160f18fc4a55b135c9565291a5221dca956c04b25594ac63d88750a55f08f438f8278a55b14fc2755229847a07241de922901254aae268823d0e3e09e427b92a9877217543fb52a791e64a6c13b52a590a64a8e46888f522814a86268871b0bae13da94fc1f3058a02ca8c7c007002e463a17ec2fd05e611d294ec8e311d94a6e4918896a5331ca48de86d58daa1e3a2f5c5eb0bce19c294bc8990eb61e4c46889490f154a56907893aa5271dd4948c6d50fa9486626888f109e5181626c852b2431180e301865f0c094a3e32084fb0c754a36382921aa517135c8c752898a9623c2428c92310a14a1e0f480690161)) (q (ReplayFast.packedGroup 6 0x6bc0114269875609a2a6bc68d289253567df86a8a2df021409a476b8ed61d8c8b754d3895e1a7c0d88234a9a31b3c36187daa99f12bc0ce8230a99b1a7c0cf8232a9971a7c0cf8234a99312bc0d68230a98f19e43ce54c58cf21e74a61d1d10d51530633c879d297f474435554bd90f61ab2a5dc6ad026252e64308930a96f022409a54b581e2088aa59c22d05df21ec35442eb85de112c17554b1a2e645dc252947f045a1dfc0808592a5f71a7497d85928f3b120c068821481271e74049516fa2de1d12a57c5b90c1e173aa56c16d076552ae23d945a84d31c1c13454a98d3a14042c95479891a51e2a22c693094a16e433d87d32889529e2d1882aa94b10542048d4ca947068c0fe54a18fce2582a4fc683233952763f48d74a93745ac411549985620caaa4bc731050552562df8154a9271284168948d820e1e14a465491807a02baa47c73f19b1523618a88ad12e251faa45c485086a1332a44c0710501521e168876901b60bb28a5c73f22955216168826d0621520e971896b07e152063c2947f894a1a54412547d917620621c7c47f049a10641c7547b8aae030aa3cc16d043551de38182648dab1b3c36a53bf85a24efaa3ac7c30b8151ce1ee807523b551c63e293c4a8df1214266546d902a4fdc411546b8e06098a457c883115d51a6456826d061d0e2e22a838aa8cf1e1441054658c1207faa31c4890999085e4539161042d518633a861f0d49517e07691cca8bb1dfc2778592a8b70b441765459889e0e32a2bc17d12c316e430685e0917722ec4b041118aae0442a2ac27f24ad514e4208918a8a31f648a1544f8932509e3489426a89b1f9ca03c4991045253648a85e08c9b47143cb864d280e2532a25d17328931a349f854478b72511630687e70b9e25a4411543b81d250eaa21c411096d51061b7943f84b60eb2a1ec785104950ee06f80228223044406154398e024b2aa1bc7e102fa0fd2a1ac69527e150ce3419167043e010c070943182ca008aa17c72d050550b6341821ea85724d447654258fd2208c9fb8812921f123ca12487990f2243aa14c8dd12c1509e3f38822a84b1a0c9f254238e7e1e6aa10c439013207f2a0fc16d076150764238798a8371f4c40a541984da0f2aa0bc0eb043550561b187e904da0f2c460896f27e1504e3f48d82a8231a5c31886bca81f1e148e2540d8c6214040d18602a8171a6435e5409874a1f628e2d1c51049501e47f8564a80b1a6c8c9540386c609b445888ad0621317e25184a518bd4fae25893eaa803184c35653ff894a208c8ba822ca7fb45cc41153fb82b6084a8aac7e922a94fe640a93f7908a25ba9fac68326494fce3f78822a7e3127c3f48822a7df0d8c46353e7a7ce15829f6c47f0cf6036c0b08216a7d7045491653e98e4e0a0a9f3c90310e9245648a8972a7cb03ac11053e3809649ea9f0c04904c14f7e0be87e107e54f7637e8262a7b71a0c8e553d984c60984361800705094f5e3418220a7ab129c21784cca7a70354083822d27a304c49e7c85d11014f36256928706554f2e02b850f0e3e024490e84f6a61714dc98552b98df64ae29e4c04302ed46060379180a78f1c7c13b53c5829a0de2194c07106514f0e34f82348003024403e8000a78314fc965521f8252487a9dfc8c711420bb29dec04504c949ce26284748f431e8493942c380920b0a980c6f526014eee34f917ea773001c13347c18f820de29b2c709009a4d929dbc0490e0e0eac13353b58af24ece02384e6a7631c2402684eca75f00b404852ef804e014c97753ad82960e840bb53ab8a724b2a9d4c5ef0a4e25aa9d3c2bb0746099a9d2c709009a4b2a9d1c5690ade17a29d0c57f0bd317a42f18670a68f011c9a3539d89964e729cfc30d26894e76158835e89d71bec29d84ea855f0134157536780964a2a466c90311990abe157936685870b0c37e939b8742099a9cac38527294e6637c874ea72f1bd427053958de6095a9c9c7b30a761d4a3afc7b30ead154e2a9875ea7230dbc1f9538f829608d29c6c71904ed4e2e996884ca71301e4143538782861ecc1af53858a8a1d5a085c0b9061a042a9c1d381050e1b0c133826507220bc48ec847507b20a029c0c2f7073609829bfc73305094646178847486430c842609190a6fb009c095937b80a64afc90e808ca6f301ac05851c789c2471c3a2406180c20ef413c49179216245a9bbc70704cd4dd61b784ad07e54dce32a8600a6e306640aa536f80d2079c058536d8dfa0992302c6fb0c094dae1289369a65a221a98ec72126394a5694a84f6a6cf1c9c37e9365a56e0a1413391a104c94d8e3848266a6c31ecc3a9535f808214f4057535d8082139a9adc2f904c94d6603481e701554bf626892fd25cd4d5e01f82609087210c47a84f8a6ab47ac2018256a6a71a742fe5351a3d6095a9a7c6a104694d360208543015d4d2e0b69349891a1a1410f53478ae6139a980c0392602095a9a2c713052e09da1bfc84f109a47ac4478257241a09dc13c847f06fe0b4424d889f117e0f329a1c6a310614d0602b829725d50ca6194872d23bd4cfe25783f2a5cf018c973533d8d5222cc493533b86de0eb299cc73105090b7616e86dea53b4a7495f53378d9a1dca99ac62b0c262eb2999c4ab23314cc634293248f471e8c90a43d587aa06ea962c06125894cbe2659038a613) (q (ReplayFast.packedGroup 6 0x57868ba822aa7bf555c9ef822aabbf195c333857cabbb0b9c12583b2a33f107c25e519b8492567246fc48b096251e48cd80e101de195432d88df233e008aaedc19f0f81576672e95d79cbe4682aeac6732339574ea1a8c56ab131a54ac443c387860c42acbd59702654c360cd930cab8b019c057559b81ea566a424c849114d49660909258879722f4455826d080a5712183c455060e0f2aae8c4a104594ba609192e8a33f08241b8919e823f18cc0fe4119823e0462a5ac1712969573e20595c8ab9b092c1d655cb9f42522481d55c984da40eaae3c8a510e956e620f95b8ab8b506422a830ea49b493400387f8ab8701d414255c18faa0ec2adfc16902e2008aaded179044d56ee2108409172556e62048cc2ab6f46b425d55b5833a1f02ad9d179097556c638387d4ab5f45e411655ad883e10845af55ab892a125c63255a9a9b208d2ad3c40920b9569684e908f0f26425aad1c46b08ba0eba08cc119004556860b38022a9c7136ca71559f875e0ec40248264ab3b0dc4011541da83a2362acdc685044556660b48022ab2f212446d5593843e564c11042dda3660b7423a5595808a4db2ac5c4952b15564e02180faab23088410f80430ff1563e8d684bcab1b3e747d4829d05223b8cac18f9eab17124c6965589820e08b23fbc6c70d861fdaab8d5710769464624583912321561e00c81baab0b463412b558380d60a02060c0c105bd56061c88474aaff108482e455385b2154aabec257231a09e2abdc1070302089aabcc4af08e94d6e022935aaaef0624349822aaaeb1cfc8475573883a12f2ab8c46b060155be246821eaadb03548b7556b89f6180a9e9c4a127a5503e251940ea84b127ca12538385564e0a1e8c50907a10ae62a482b8aad31eac737550d8e265432a79c05729e553c628794f0a9cf00c4a7353898e664e22964c05f2591251e02b89468efb00243be543d894650f2aa0c68b2a815406379950089eb016427a54df8d26537aa75c02929d5507e246941ea7f712049fd4001804e00029a0c51926814e4e37d9392a73f015c9cf43d582a20f5241fc241107d0db6120836c85a708fc169556389065372aabc6952ac54fce24f93f2a72f00e49cb53c780ca4f1a95cc725257151ce0f19472a7cb123c9f2538185764e029d4c077275143ae255922ca1d343ac3fe8805100643a248dc2051235237e10388de8f831a84aab439987321f022d7c7050b5d545e26c9516a653150c994496b80f225aa92fc04d24bd559e25594ca87170e2c17354dd8cfe5372ab2c67923a3120431586a923a2536aab1c4a51045558613e9256a7e71a449f9555f8d2212643f3949b1bf9557623d84b48ed71da43b5555b8cfa1e72aacc69522ee45cc11583c1104554ee33f953aaaaf12c409282388be71cbc2f98502aaab1a343545433891e50caaa9c0eb28f1554649286a8aa9f1a2c33c86a89bfb108425e4dfb9bfa37ec338532183624c821e1d173104a208432783c3118d553620284bca79f08b49e78132aa971a4c0c1822aaa931a84aa3c11722fd551635495439f7e208aaa0c60b234936660ce84af07dd306e60d80d31b3154fe3428220aa7b212c116553b81a60852a9cc6770d550eee24982d1096a115c1dd830eaa6f00fc15e9476aa6b15448f843d1805a1c443138091109a483c30684f6879f0f4422783ce85130a2411a47c1829a1f029a2c057268916be02584ec85731c9c15c931b0b5e1d4aa99c5ed0fe94a4637f9290aa631aec41454ed80ee4b8ca7655018712095a380c7012a0153b62f794eca443488413b552f858e1d5aa96c06f037d343e61380d11a1d38ee71a8e410a0e38ea900c065240124de0328936aa5300e49cb85592521549601c86f5241948d600b9234a4031c7c9004aa7954e2ab40ae8abc954f05840af8aa6a9f3221c43281909d2f057c12b4e858dce138273dc525287139be265882a9bcb0124a3b4ddb80e254926ebce6f1bca375c14a8dda9cc3012ca7c4dd59cc237546f24e6faa5239ea730ce611d0a0a3c7374e61852e0a747304e7b9d2e0a5c73d4dd59bae0a446ea552b8e021392a94c29f05263a12a93c1a503f154961058207063a049aa91c1e1015551de17d9476a74f1c1c9d355218dfa1ecc15f8752aa3f248c2c9551d9112255a583caed01b62c1aa82c7052a09546e8c6920c89eb142c27a53858f660b1c9c25519828200ec05755178412082c122807900455456147808eaa2701d4a88c3dd0501543e34a822caa1b1b8c14b8744aa1745e425c537f80f24dfaa84c8a511b153d634a943522ea480a9e5c1cb0bb24f2aa74c701008214f4a7a4b1da9d238d2578cb1d1586036c57855078e4e1d429ffc69527fd541629c84e4aa0738d42858e3a84d3012413454f78e0253daa7fc70129fd540629c94f6a9ff15c404944f780b213daa7ec3ab02f148ae3ae922aa9f7135c26c854ca9f308241028172a9ef15c427254f58ae213a2a78c059053253c2a79c29329e3075404854efa55e225c47984f8a9db0824233846d040e06dc0df81eb07e1539ea73825497c72bc45f180d31a1d53ae02a81c3011553a671d85091c89539e446885100011e8639087a0a9671a3ca5952818baa0ee402a81c3250153962f683f2a9c713642c954e1892e12e2a6fc18304514d96399807926c9537606d8214a9b719e49fd54d98352) (ReplayFast.packedGroup 6 0x375e1d584850252118c1d6816f1bae0404a448d471b2a339413695cb2c86019c2cf80ae9baf382c44d8dd71a8e36547738281292e3e84b278f929dcf3d547cf826d1f693b969368ce49c1704a444d859901f938166eb8d471b2a595c13693e89baf5a9c6a343ab91361214094870704ca0eac0058007007e48246eb84cd03ea0d643d8819d050246640808ce52c82414cae582971df1375e77281290e0e226c1328009000e049c1d5800b007e48241cb84851a8e5a9c6eb82850d9a0b7c7024dd7913659b41f881a50f7e1fc496b86cd05be57a46eb8ee71c1611d2773cdd71dce382423a4fb5994e03445ea4ee7852a0a4c7734ee582521c1c44d82650012001c093803f050204a41ac96571a8e5a9c6ca826d1f6a1ecc77256a989463ede8bb95889dcb09b47db829f1dc95a9e0838c9ca413129c255828103fe07d40df86330faa1b3c90496572d4b590477c903b052e414ab51c64b1212173ab50d1592d3f5a1446955eb88fa12e446a88712bd5193625187850c995a765cd815d18415a6e25f8134ad2719f4b495699a59e164ab4bc19b25a9204e40985c7102d5a5633e847d2d2705741095691a2f25622b47c29120755a360839654ad1745cca1a568983425152b43c7e910295a168b988df8936237ab41c4ab09995a06396878eacff118c266567d80220a02b3dc695094a0dbc1f8966d2bc71f840be95e2ac771c8cb1d87f2acf330e43c28bf8acef034c10846618cc259d607080c2ace7496496a4f958fce4ffa1e0cfb507823e525bdcd2d18ca53d45bd55e1894a1a54af0947eace3412c1df905cacdf1f9c6c6566d86de0fbab35c06900ce08c2b34c6a12ccf08d4037917eaccb122c0b880ef0435598e055965f007a086ab30d17327e5597e01d80aaacbb4964118565b8caa19642c955e98fc257a49ff8c48acb301a40da5657998657a462496558fd24ffab29c03b01595856b0a8f20aca345cc4104e799d423b3c14d8e78ac571cc403882849c0b58ac7028474ac9f0f047d7564d8e461fcab25c067015e00240935645ac8a34b2b24d27f00d202aab23c693094a4fcc0c495e0ac8b364c99f8c7cac87590c14c82932049590e77b828d1de95906b20829505263c02b20d041053e3bdab08ccaf19c6330c624849b2c2158fe2519426ac7b41fc840879320f958ee3638750ac730a6c8205637917a21bab1ac829099958ce1b7962d833a58b46cc5631a1923c8414c90a8abff1a8411a95ff22fd58be14d9024ac5b0fcc398828500e208c2b15cddb1c053e4e03880751f2558a63f490a2a93343b480f81c91e894cfe250961091374cfc6d59499086a10cc213889a92a721844a9489b99ca2ec40428d9507f60cbc1a48d472bda371c24d873f054a226c8b988deac4f129c2665499a932327499f8dab065e351c25083492c2f58446e355ad801606eaa4cd33f1b5652641a48828a93312ac24584cca67f12cc1e595ad267e0fec2148d95097a124c469917729320cb4abd5499a67e0fec25996171b8e56b425e88d322e610a46ca84930fd2237c4108d470efe0b54258812529314cfe25983cb1762108499f56118f0a56248ba947ea67f12ccb0b933eab5b12ccb0b95ad025212cc1ae55adab5a12ccb0855ad896656b2b08d611040a0f2c221960f234156b6b0b882f079656b482e56258d2250f28d2c60f2349588e4408107115a0c3ab10c1b107e5587e0be8234ac3b1a54901561b80ea4beab0cc0070501585678c82911e91584609483cb2c2e20bc72e8e5f2c2246841ae84292c3558461e59617105e5844196961508864172b08c3cb0932585cb0888d322e6351c6e388df1b29585e19984990796585c5d88d471bfa557c4698dc322ee534cac48c9cac2f58641e59616ac3320b4b0c561baafe2ec2b0cc3cb20ba0d14ad65617868a110ab0ad615083a101c6615615972610145af557b9762351c64e957b1b29584e1b8814b0759584625e84bb08fa2cf42038c16abdb57b46ca560f905a397ab06c8a51101582e3278822ac07315cac48ceaac03234c25e55a7aab6315aa33c46306e2510692c917ea67f20c482e48df8fd2519a183c30710410f2e094933f091a05b41e58d1f2c02347c23d882d11be10dc2158d952c060d5246fc49908f612ec4699173284e370c46a88a302da123410295a71b2a0dbc0d283ad04960b9c16782d11a8e12b4ab0847519ca107c75043cba67e2a7c54d8499288210dc2158ce51b2a1fa4aa688d322e6509caab88231b86327434488df033e08cc6a381010795510699f882d091a05b482e841f08123394a208d94ac131a744b5560790de556aae6c8a306c25634ae682e6a67f30ec23e8499267e57e468f560591aa21c4aad55d78856549a99fc82d1cba30ec23e933f1a8e580caeb8d94ac07126420487e90972234c8b994272aae370caed8c9ca67f11f424c84bb11a623548bb917310e25624a13953b193a370c6df819f2c061f843f48d9506de10ac99f560390421e142cc8dc6ac03031406a82230d0a36faaffc19524b157f6a8494aaabf703bc92c55f9ab6e556aafbd5b72a7557d612e83acab1b055c33e8212a2bf034c8af53e9ab1a4fa47cf55f382de0eb2af8c4b52aba11f45f455ef88fa54eaaf6cce504da351aaf5c67d042957a665781071891579e033806f03ed574eae98d02abcb137c16055e3aaae)))) (q (q (ReplayFast.packedGroup 6 0x1ba4013825723d61eb449e90970e8a0b940438b7096f7075cb3d8b4d9c16226c0eb8129086a10cc5a684ab16f64ed432a96670502375cb2b80d101aa132c1ac904b1f6e1ecc342908f052e336a6ebc89b03ae10d42198dd6a76b2dec1108dd72cae03447dbcb3d010a2f526ebc12909960d64785859f01652dee2658f72969b075c21a889b1f6e375c5bd80d101aa2d34af491cd1b2a53d45e24e0b9136075c1bd8129018a55ec70595ab06b61e44b20828b105a0ac416382c50576412c8478f0b20721c4c374802b04ae47ac49e87450a0a145c9da906cac835a34ad5d64103ae04a421984ab2b56132cb4ed5d31e15382e44d81d706f604a4705835b0f225a34145882d05620b1c16282bb2096423c785903900ae1c4c374802b04ae221c8f5888f127a09e43a285192d2314443f4908720f654cc851568d83ae59eeb208442aba7574c5d84e0b818a55ec10381d70956382cab7817102d2132c72f91b32881382e44d81d7086604a47058358acaf2dc40428ca6ab574d3c034965eaaf7075c1fd8fb72c7236acad5957b097958e60eb889b025258e27dbc1d7086a10cc5bd9657169a3edc63e87e904da132c85192f9209557f6afe9622a96b1a1424694b49baf375c675565590e21e72b27c7bf23821f52b20c1d7113604a421a9639886e0d526d1cb9b0c36368ab15c9150bbd589e2df8670abeb12340b895f4ac430dbc2579620a8831a848d39440ac4711ec25d561791a637f2326c67b0c99580e13583eeab3321fc43581da8efb123410286852696246c3be95992add075e0eb88290f6a075aaf8c6910c1f1fbc9f9860f0b7206144a653bdabd64ef41d6557b91a645dcabd53df8d2a12948bb917327bd375e2518dd6abd70eb438383b0ab3f04a41ad55798fc2181aa33c59f0c814fa63509466849712340b883b3008a086a0ebc1d704964fa2a46c8ff1212158432885ca9e370dbcabc445788ae5622632d6912b4d092e1e58daa83af075c125848d2d06226c6328d47193a524c6e34ee589465232632cee519d5115e441845683af092c78d95ed1762075c1a7824b091a5a0c44d84cd1892319423184a72b3e31f4361826d08160a0c81d41d7869e092c24684cd03ae092c2469683094657c41688f1b2bda129caf555f9818a47320ebc24b1e3657b45d8834f0d2a092c2468caf010a133423184a7076234b40ab81812406102c43f886b03ad57c644d824b091a5a0c78d95ed16e20d3c44d8ceb18ae128434a8107194e02149e755eda83e118ca4555d3810a339278dcf1b1a8e092c24696831136574c1a7962705a2128caf54fb7820e128c7db965710ae021409655eb993a55ecaf69622abd33624a7a8c92969b2e4cb468b4cabbb041c9ff55d3891a05b4a3c948b08c60d3c1d6870727793e7e4b988832a9529a68b99556878703f47b5424b849630ea1d5c4a311560f0a1b5c1b12cd9092e1d5889b1e1a29a46a384b3092a11f444d8d1f05a23e7c8bb820106f656244638c9d06c21a84125845922fe04041b554af88fa52bcad355cd90e25a4aaddc87111aa569e24c84baab1b01bc0da4307893645cc45e8307118d46ae16882e694d336ac24282010756351c78d848305a229a41b084a3118e03447cfc48310de2284ac695dc94d30344125c483075e0ec41258e052b190eae44d87c9075629a46108bf90796125459e84210c4e57c482888d311ae18ec8bb8845092a562440a8bc50fd23e7a534c3ab11360dec53495cd2ba646ac068848304020dae1b5955aa35729a42418101020e57a424a95a723560344add95eaab4f2d34ad391ad1bf957a65cd969d190a189cb4986a125aa21cc8bf817d10d612bc0ed840f1af5574e068848304020dec1e5955b10de0dac4888101020e32143509193299a4b546bd8da302fa1fa42dc860d0bc31a442f055cd913629a468583cb08fa12545b895cb897652be8d6969294d334dc67583bb88fa1264afc436b89460b44437887510e2458445588c710ba229446a8315061e090409682ed05ce1e243c38057051e1bbc0158257110e223c13c836b077629a449953e9976255fc6d5519989461e1418a4f9fa9a6305a458c4ab22fd22be39e879a875730ec6a383ab1e360b446e384a30f0a22bc18a88ab2c0d22be45888ae87570eac61d48b189563e7a1d5cd47075612141008f1b05a2120c068834f23322ec467284a3010a04b442e885910ea5734458519982020d3c1d588af1e3612ac3e48bb119ca0214118867d02ba556c0be887310d6242c0eb94af081646646e152098e5e1fca8ccd3211b293ed635091929f3f04048cc43ab890a0eac45784ab099a3d561a788289e3b128cb0b8c9c9dcb315c99f8d1c915f351c25196a71dca129c78d82d1193a59ecac4826b115d3c6e44d8d1e9dcb351c6ca96a72caa3272702d5c705cd375eb01888312e6574a1d5c12911360d641d584851136382c6eb84ab2ace4664702819d1e39381608087f5291238146538bd51986337c06887ef1ee13816af68f1a9baf0eac2428dd706de129c1d68e051e3a078426687b11dc93c761b7966d2c560fca702cdd7094e0eac2428d472d4e33942668f9d1f421ec414d8fa89baf0eac2428dd71c0a0404a448d471b2a33941368f1a915f22bc1874f1b899a572c81287b12c713c3668f80d118753b9e78d8f0d05363c72702c3ab1c09) (ReplayFast.packedGroup 6 0xffcae44f0dade60b3c0948f0d06be3df468f55fbad72423a7bec2cf1ef9567e12690389efb075c672824d1efa031406a91cd1b7d3c361678f0d1a3d50d6217905c9e1b063c12681d71e1a3df67b9926920710c561689402859f0a2cb6282cf1efa0cb414596c5059e075c18a84b32d9250d420a96aea86b5bc46a34f7d9efa075c25996c904fa49bc8bd91d72da65b627bec4b32b3d0c5620a8d6e859f5c440c78f7d065a12f446991732dc212f46e388d9108e0cb478e82cf0ec2351c3c28796859f126425e88d322e622ac196848f095e2a6c54f8d470f0a5b9441081b126421f84080831506260b3c13583f507f20aec1ba95fb06013df6b8884b302520d6c25e88d322e63df48eb93f19b2a50d464e4f7dae2212cc094835b1b8e3df425e88d322e6075c937917b193a1264a1393f0a8f70404b534f7d865a0c7c18e82b1056a0acc87d8fc321ea3ca409587931efa51ec87c560b81e208729f8cdc30f8306c43e04307a2e6582c1834f1d9e3a351a327d1732dc6193c9f85713ac2e594ab4bd2592d2e008a90bc72f242d5c46b62834f1b555c3e3ec90a0ae1b0b4423f889e9f3f12947cf9426ad4f1a74b53570588020e32b62c18f2e0a5b146d556d782025b5aaf1c4ad04fa129434a95612bc60fc2b62cf1d2d895c2e253842d09995abe0eb8c712d5e3492b82d7051b555c268eb835aae0b122425583411cbe5c143bc90972e0f36fc68f87691b8d5c16350820523661a1448d855123525102b81c7050fb5472624091c92d6d580e00d8015024d0c3e22a83612c060c3ab80c40107994fbe24d93ee8f8f1f1c2df8378adff0ff4abd418f831e3392b7ed16b28695b26b7e96c91ab55bf620a84031af50dde1bb83f0adf714c40565629ac525be6a6587f48777006407c418f831e0cb41dd56f782fa1f02b7ac4792dbd5bb623e84ba831f063c6a396ed2de7075c6b856ed9876128c64e958918cb5b3443e418f83ae5bb40c78bd5197232bc667847d09463192b71c3632dc5064e43796b6831f075c6b88c3b2dda5bcc6968dab08f23192001c1930006063aafbc47d2bed5bceb768d4718760eec1a284a31b5611f425d88d322e6534cb7256f1895e1e1484e86a10b1e45fab76d6ed19c95b0622a83612d815bbe3f390a2addb0d041dd51c982c24722b75c17502ba3f62b74c03b01f15b9e361878eadcb371cb128dc2adc71fa418356e19a8e365446f8dc6adbf1264b6356dd91a65b6e8b99426adb3075cb6c56d5a2ee45cc1e5947f02025b5242fc85f09792546287871f12a15b66638917b89321a548bd84bb0202234c8bb91730456555ca3f96d782fa1f843bf91b8adab1dfc19556d3882a3212b67c7bf0fe53196b6784ba8fa3128463247cd8f9a1f4436056d18e4a1b7ab67c8d52d9b21c4b5b56cb8b721732b64c4091a9d5816350845922fd5376a2d95c729b949763df94d10fe534b6251849f1a590eee1dd8c9d24ba36ac24b8d1f2c0a30eab03c27d237149761dd8c9d1876339468f96c5020e0c5cb0343bba4ba30ec68f83bb1b555816b029622ad8f105425c56c386ea558292ecce524ba365461d96c32d8b0cd46a356c39a3e075c6b8836309020804168849b118e581a92ec42d03ae35c461d8f0d095604a435091931762056c20d925cad830fc4b5fc26b06215af622a837d05cd49768bf8f611fb2010c92e5245893e1fbc92293f2ad771bf41334317a2ee0f2a189c31708a20c4ab5cc6f90ea21b3c3eb56b7890219f40b08212aaef1274abb56b590e2084a9b1c04d26c55ace37c87d6a39347241c656b18016004c05556af83ae4cfc6b75377808a4ddab47d68f20a55ab607e8f72acdf1fa4b374a6994d2234ab55c47b05d156b6b0b95ad01f55a9e2c984fb0b695a4623d82eca937526c25e568d876201241d756178022001c07d55f3803a003c07b558584ba57caaacc49f2ab221baa87c695094a08aa9dec4a52ab1382e01d932687971294a8741d783ae475c1e5489b891a4ef21e5ce0b1b560f2c5d88c9d092e226c68f847b2c2e0fec25a88d322ee552c6e191732d1a10a4ae981d70252561441686952a1e1e3478595570456040405987e102fa13ec97d561783ae5a34256836f1c1636ac1e58bb1193a4f7cb0b568d9c1636ac1e58bb1193a125c44d8d1f08f6365420396909baf375c01f83ac9c1712140eb84a91c16109cb2b4e0b993a365424e968d086a2ec434a961d0fd2382a9dec16d277a51e2ac2c1d70606226c1bd8129105e0d7c15882c7058a0aec145904b211e3c2c81c93450dd200acac256998c4e188c5d05691897245e4b0e568d83ae1214b3dc4a92caf58e42665641ad320caab1cc33d105157a614a8f20ab570b6c0718554aaf7124c25a547b8aee1de29dac86b10fd45d637f87749f6f0b6ca3d4e0ba2ea208a3cac8470f29375e1d695eb04c92dee381877496e306b40d38022878b127c34a9557078a08aa1cfc043008a0eca0ebc89b0252075c1cf842708520d525a6cf011dee0a4477a439f9136075c0948b4d073612141ce839f06b61e445b8828b105a40e47f590a1006a1bcca8082b1058e0b14443888d23d6412c8478f0b111e214449e80570e2609e49a096910e892dc60eb8b4d090a59ea5a6c89b03ae0dec0948e0b169a0d6cb1c879116f60a2c4168f7305620b1c16282bb2096423c78590390e26)) (q (ReplayFast.packedGroup 6 0xdfa1c5c47f071554a637f9528a9631a54a5854478d22511a97ec06325f9520e03b9482aefb127c694576d88fa5db2bbdc9272aa940f6346903d0d515de62f79760aeef18ac5a05775875e4d9c1d65773a9ae3062bb8c67913b15dbe2418214a61f0914987576da5ea0852b00d60107950dc60b38370a897512c492576b820e565abb4c69d0b25574608395d0aecf149c31f57658d461902bb1c69d0bfd551e32f9546aec301dc281575f8022001c07b487b90f61aaabaec7330dbd5d6eb0b822087db0fb42fe5571aae2139abacd72d2e5d5d5e34684992eab11f4323572f9e5a5cbc79e57538d86140aba8c48304255d3e8eb8354aa87550c355574d8d1a501aba5c46308b20ebaba4c68d09325d1e23d8646ae8b1a3424c8646ae871ab4ba0c5630979006600c800b01f55cfe0a78172ae7b12648f04f1b840e3c6ab9dd5bf043d5ce626e86db0da21fcc303573788fa0852b96d72d2216142c890573590e22354b99c49909715cc6b968f2d2e5f142479a572d8a22145c881572ba9ae35d21cfc39f0ff10dc62df8370ae5311ecad3566d834a59b2b93d1ed09ca47dc38283b2ae4b1be437e83aeae471a3435557218cea535ab8bd71709cd5c7e8bc9622ae3b18843058b98a03b1fac80e5571809a55c2b8dc67729ad5c66351882caa8b1a34aa25717891a05c4023821aae2b12348cd83b1075e090cadf53f7a7ee2062b88d5af29c15bce92485fcade3090c12282ccadcb124c90242898e624924144537181a62eda1b8c37126e10bbe34782ef04515b8e23e9266adc319e433b8c32adb319dc593568fad1e409ab69c009000e049ab62c613186d568602195a0ad8716bc1d756b9a04e0b9482a5587ab0e107c2048c42ad3b05bc02755af88fa11ec5f65581892a32ba862c06d007e02ba43dc87b045542ae34782ef04552f0606a80d11781429e24b95aea14b00fcae24f2587365602789ccfd161a53146074f0f8d161aa2773cf131e4a3c3c148829d1dcd3c96789829f052a3b9a787cf0f052e4292789cf131e4a0a3414c8ee69e4b43141478f249e2742ac85382931e2559e60b7816724b155c62458047009655c2b00d1772c0159ae03780712cd92f860698be09467041c51956458cee325ab14c6771b41567624682052366567423a55eb8d9e1b0c3ea55c181da54faa9ec68f092e54f2acbc4a12965561e622840d18ed506624d9418aa8f199c2c954dd87621efca01548588f62be2a0ad5970979500eaf595c0a6b31a2c2ef5189881e2c328bdc0112b0d35be08b94cc9a5b004c00381789a3b045ca6742278942080c1134cafaac646b4b114b3d89324624a1347db8db61b243ed4795895e552218ac0db0ed253720c9d645031e064c18a8d6f19722c24182945f18e2359419d8d250f0a0d1c39f8cf728fe1da43ca8970862b0c541a39628862b064c24496452c52517cb058ce5062a093468f4315ae0e1de485e4193ac8a58a41828b3d032635bc65c8c711a9e129418a4ca78f0a521218ac347067633dc692878504da0b448bd4193ac8a58a41828b3d068e0cec0c98d2d26b2329c6578c1717d22fe4b3c847f062932beb14833b1a8e1204b229629060a2cf41a3833b1a5a064c65393590f0a500c34a8d2d1a3a340c1ff9414994f4d646538caf19860d8cb86896d11bd500e62b831518f934763c2848105a2500c6ca41939a5a4d6461c8d1d1a8a364c24082d106c6231c0c94b3d967a35c2a1ac4832d252cf6b228b3d0832339259ed4351679494690a872124a147263e991c8860b1a842559546844f45dc45e88c7044e0c141e45645869a58a60c78b2cac230d8cb86560ba4d24f8410d55fb87ca4762ae9c40f03b956a638387d6ab371f4c6b8552d864e0faa9e6d603279a1b7a9f8d3f12a5956369f8958cab1303bc1f3c16b043505461f38150a8df079c11a5431807e02aa9f8c0190026049a9e6d235003a049a0a8c151276b1f141bc53598402080c5e252e98d0a05acb055245832e5b0a900d18927e545ee18888ad12e2237a78ec18924893c36219946e9737068c03381fc86c31a7cad442d3a76a089a0c7c1d7031e35c2167d589020e4f420c7c2cf1e1a063c5cd920126b2397478e8dc71b56126423c84bb11a645cc9f8849908f212ec469917322ee0b5424782e1025245ec6728c9d08220f2ca3f81030f0245cca3f877f22ee0f2c0809557095a0c0c16993cd0cda5a9c3f38dc285a745cca3f955722ee0f2c34a822b04064f7c1b085b5118e141416988f5257e438c27d852d1b86176c876517b891e566c0b2816b08f22a7c54d8c9d22f64ba413f848f2b3656ac0b59430a6b304a49ac5201831e36ac24c84790976235443896b718752e6e167818f1e1a075c09495fb091e0d7418195d31e1602ccb31850500a213f4035907b2096480438f9141173623d482e889908760ee413d55fb83ae2cf60ba8b3d1fd54d668eb835c9737104420b8b9a9b1b18ccab5418f9e1a121c0c7832f27aa4d646c68f1ca6b30b3cb41905d2c8a0ffcb084d8d885e12acab396291b1a1fd4b77418f9e1a0cbc0c78f1d059e3c3424381292ba659aa0c7cf0d065e3c740c78f0d090e0b3c0eb812909561334b4e8441269e0f749ac904b007a00fc9359039052257eab35c4ab1e1659acb3156af89564d3a9e7c107279d57262519588967b057c0b08b3c9efb) (q (ReplayFast.packedGroup 6 0x5f8c40d86630cd23a9476383a31d8a172470c8ec30d861fc491f87f29dbb00fc1d081ed1daf5ac40bb4dfb9d824d6c6fd4eb19d623b263758e469d633b2437587b51d613b2676495311c85388e3fe95311c453b3e40e831f2d013b263758ecf1d631f844a483a32f95387e76e8eb10b92387a761c0492735388e1d18ec49c3754c476a4c438a8e07bc65549499d9e1ff476e46eb9886151437e97e316f61ecc3a887232fbe1bac7688ec10e1b1ffc84a46eb9886151437e97df12925f8c3d992150ea21c8c70d870d2a0e13443ad8e231d5a3a9473f8eaf0dd608f495d87b92855388e3ad86fd0f665f8c3a887230e1a541c26886ed1c463b147638ec91d061ee4415823d126a132c44887771d29388e37e87b32fc61d4439195070b863b647458e2325760b0c47a8e9b11321dde14987769d7f2384755d20f09e9388e2e28e1c9c375f8c7558ec30b86171476b93b71c3537ee2ae8dfa98875f8c3af494992921bf427797e30cda198c2a48e21028a42942c949498dfa5f8cbf589491bda1d5c3a885450e46378c3ff8dee92931bf4bef472b8a0a1cac4a48c431c4647b4be78ebf1bd65f4275fc9490a0a388c8f6872b18865f3c712cdeb1d7d388e28293a51c1a310a6f5c6bb1bd5388639092de9c1b5f8c336865b16f65e842be4deb8f5e20a2621cc4312921cacbe94c4392921cac28293a515c35f546f085091bbd252639585052fc600fc4a48c432d764d8c6f58eb52f8e32ac03580691c463a040338e0f0cda198c234846f012e07cc5708e929bd71cacbf18c4326c600fcb5d894900ce01a403581451bd614247234deb8a0a19b4331846908de3a9c73f8e0d1c425f1c94f8ae11d21310e28297e3188632ae0a280b2988725240338663002e1cac40e866d1036090c7128c431d6a1bf46f586de98872524034872b1c4601ac74080671c1e025cbf1866d0cc611a42378ae11d2607ccbec4ae184720fec14a83bd07de2b8462181071956164c39e878d198938964a4846900d201acbf1846f2a3e143428497ff07f60fbcc02980108c211bc71297f11c416016230846f1d0639fcbf8c1ef2fe160061de8295198d5ffe230846f2fb207cc0f78e912fe34a341d857d98e5614149d297c6aa3f391c4a480670e56141433686630dfa547a6f5c7210b252526bf1803f0a0a0514057472b8a0a5f8c39597fd12911cae6f597f90e565f5c7534deb8e56141428c93a51b97206c7528dcb2fe23aba6e5c8050ffa3a441d18eac92931cacbeb8dde8e57090c40d881d09b2600436f872b0e1a198c32d866d08e6485cbae97fb0a2e1b9c26785052ffe37646f78deb0b12372c186805d047a5f645bd8de90eb61e2c4a28949126a22643dc82771bda0a541d18ddcb0035fec28985170a0a373e38387030dce133c2c4980100a201dc03c806d1b9e37646f18de91bda372c38985871bd61d6c18686c12fe637ba360c23d0f720f1c3609803913209eac00c6c30a061c1cbff8de31bda17b43fe8deeafff5f8cbfec14521895fee72397f984861bf4b6854e5a59e53944b557f780aa07249d7575d903a206c26c975cab63206cad857f590361cc43f853ad80924eb2bf9c81b2fe1482640d9208afc70aecbf157f18e5e17b43f855a99d5a202475243a390360e8cad457ef90361fc43f985d507724a9abf1d7e3057e391abe9c5052fa5042e02b812b02155296a528d7508063552953d2a724615fb62f887f0afd71ebc6f956d1903a206c26c96d0afd3011417c97e782721fe25bdc7ad16f55f8e718881b101e202cad897e2afcb207433684730cc6196c7578ea309b2485abf1cec51dba5f863da9530afbf206c3ea54fd809a53f275bceb716f61eac75f57dd8aba1382bedc7b510552dee40e8b7aafb320743c887931bd22dee17d8b7aafaf14149d253af8a2e4ebabeac5110a2e3a8abe9d3a52f8934ae3f38d2aafa33ac42858df294b31f9c52c57cfaf9a378c759850b1d495f36be68ddf0a1e3a8abe6c5070a2a3782b26c81b2c995f2e75088051dbd5f2671b85091c795f1ebe385090a1a3a92be3ceb30a263a8abe2ceb51d4e142c6f342ad80d600fc15680aeaf871adc2f457c182e6522c0bc57bf965e1da459357bd8912086abddc3a124d148863899220af732d3414e829720495ede30f86acaf6b1e148f057b3892e1a3c323557b881255eabd8c69b095608d2accc18124061004acc57af888a0fcabd4c0350de609629bbc3a326ed4b36034803d25995e9ebd397a91e755eb64449394af5711b423383ee9ddb5eac7a281d31dd95eae0ea81cf200558c6b188293051a3c62bd4d1090a2a449abd3d7a71e8a142c88857a78a0e143c79957a580ce02b2bd1c2bf2f4154560159514af430be4aca53618a924d82918c71f24614d861649360af3f1c5c499579da04e40ec1478ef8af3700e412c57998d1e1aac7df9556af2f34b4a485795ab8a164aaa1c68d2a854c6e01e931aaf271214ba584ccaf2318ac35652f7a5ee1a9a1b0c4ab06c15e3e0c0849d21555e363418222af171e5cbc4c84712555e1e31486acaf0b1294a1356c788f25b1abc1c73f20a5491e168924728795e06345977f8c261aa2b41c4a32a8959de33f9676abdb10d4af643d180b20f42a78c02b29e1491621892449c1704fc705550189125a0aa6dc0352a013ede24094da823b04747db437f806a) (ReplayFast.packedGroup 6 0x4636315861313494296257819d2721403e26c869f033e534cb9c4fdbae6a084a797c7d31fcd21e6b5b88790b9d3c7632087549dbf28347ef4edda8522062768c4991da10ec624283b09da311e4b6e96de9d9b20c40c74ec986c6100c78e4ec1a35a084a1d8c36f084e0ec275ec36f084e129c1f74e1389b241ec7098509211d3ae6251903c9d6f397c72e91a6876b0ed40f883ae9d6b1264aa24eb39e160a3c8254eb1a10641441c2902c9d5f1d5454146658cca1af2756c7691ed5296e1368a5a9d4f1d542ce8a829d4b27d40838a389d471a5c2ff4ea189564eea3aac6230ea93a1e34d87af8d061af23aac7550f5e0b24743907c9d27195410f4e879d0e142426b90609d0f1364837475589b241bc28286d10d921d5426b8e3ba0fa142483047af89ae136471d8e7d0a0a1b44364874f09ae136471d8e7d0f5e5e9a73ed72d0a1e146428a91049c7738ec74987af1cfa3a1a749c4d709b25e9a73ec4d909ae39f4748c5070a1a3cba527c7d3149d3a1e26c84d72e5d38ee36486d10a0a38ec26b84d92e621d3c79e4e3b8d921b4428284d91d0e141c71d4e8789ae136428286d10d923cac796850d0e9e3cba73fc4d909ba4d4a73ecf2b1cdf144c79b4e3b8a261d3c79b4e25a0c241bc2858efe90f71a3c24e887a9c3f1b2436d87d49c2f12c48bf4e158d3219c26f9c4d909ae37cc70b8e151bf238ea70bc4d91c7a14247098e469c2b385426d84dd0d6a1ae43384e159be6136483d85071bf2421a709c5050da21b2426c8e151c2641ea70ace150a16385c70f8f0a9c4746349ca4e1f8d921b449b04e178a0a1b443648e129c2b141436886c909ae41b4709c7af0e9d383e0ae8fde9c1b10acb364e09847e090444f4e0181a64f9a6f9cdf309ae1ad435c8e371c6a469a6fdc873121617326fcc6bb1cba37de35d86b10d6e397c8d34df389ae41b26f3c5490ebd37861ec92869bbf01ac90c408b8256022a6e6c0551b993766447920f265609e26e7c6e90e89373601581c9053202426e5c0b902564b226e4c69b0d7936d6a0296f89b07010494546ed8dda37ca671c7430e7a312a5bdcb7b201e176c83c4b7b8bb2175c80a4a0d941a3f6c2e18fe6941b171c2e290689307051c9084949831a4a2427c49418a861bec49148e58eba5b9c3b9481d903a338c39e8cd4903b1cfc3a18db485870b0c026870923dd1db633186690bfa37646f78de11bc60efc2eb8d828e0f14fc9d246ebafc2397a1d1c8e512821db2161c6eb0e0e0b0c1d18eb51d4a379a1d1d7e30dfa5fe46f085491c4205147538eb885871c1c37589491d463ad440e82c30746385c2e48eba903b1bac7498e251d66207439188071d7920763758e930dfa2decbf1881d1036090c36f8a172fc6090c40d881d0dfa1b7c007936d0042007491a86eb1d460a4c7408e0d23f64d6c9878e0f1bf20cc42ae812b1305252638397fa8e571ed473747078e0e1caa4a1c0692a451cae74385871c9d1c1e4a18e871d621c3c5bd87930e565f8c4a48dc911c62834383852d1c620a7c66c470796f61b8c375872b0486372c14f8745127624fc44788511b9a3ab4383975d2fca1ddc73f4dcd8dc61cac0168df31d0a373476287071bf53736395802d1d0a156414f81d50b8a53cc9d780531b9a3804bf48e109b9b5f8c1218707276e3a826e5d7e31d223a5474d85c5276e3852506c943141a202c74885c31d2928364a18a0c9b931c3c3c9875b0dc61cacbf1893d128a1d14a86829f1bee39f24a4cddd101656c46f649439d0e3ac43878b7b0f261d6c371872b2fc6372c49e893b11c6223c4a183a31c1225246ef8ded1be617246e48dcf1b993826bf18df7a5864dfa4a4c3a311c62dec371872b2fc625249cf8e7f1d1637cc2e48df71c26373e17c97ba92932dec387875b1c1208f414b805704f20ee45bd86e312920e8c9048eaf1db2133c3e589349b970e8c26c8b7b0e56207433684730cc6196c12189491c46202475b92172fe6387c741950d1b9e372a711cded1db2543470f8e8a92930e8c39a894910061ed47114eb79d8e5f8476f4eb18dd63a940a28ea70a8e3acc758880f1d253ac637580b510123aea753c03f0efe5f8c33686632f293a96bf18e1c9b9f378c2968dce9c1316247044ea1aeba384a743c6eb1c792dee3758eb72ff23a1c5bd8eca9d0f2dec7438b7b2fc23b52743cec1101256c47684e1d8a625ff26f9c0332fb9257e39197ee8dd756c47648df30c1256a46f98ec90dd60f444af85c30b8a37b47508e1c92bf3a9476446eb8dd6257c7538df32b62170c766495f9d0e37cc30484ef1036198c3348809100656c46f68ed9052e257c7454e87ab621bac7238df31d0e3ac47564ea59d0e3a946f94eb18b8a38747508ea5901e3a6a750d7e3028a3b72743c8091be737cc7438ec91d42202c74a4ea19d923a1c6f98a0dafc22832747c93b241e3862506c80b1d412656506863313293a1ead88e529c331c4427a4dff80b200a40e780909bf75f8c33686630cb619a45bd8dfa9be73ac472c8e191be637fa70fc81b0e620f7c3f94df38f6a0e8c6f98e1e9bff3864a988df31c320e8ca988e1e9be71bac39597e310363b0c1d081f127c21b84361870308821fc41ef85d51d1e37cc7538de71d963a1c016923111da238c17c84e10aba37fa747c547195537ce6f98e8f052e5fba70cceb109de))))) (q (q (q (ReplayFast.packedGroup 6 0x4862010ca231bf22a7c4d989e2802f005c00ecdf90cea2a7a00bcdf9153e187c6fc8a9f003a005c09e9683065e26e200ecdf9153e005c142858b09b2136c3508593024a26b4bb88a3f0c565a0a00bc6d10dae25ec36d86c9003a4f343f082851446162c26c8021002e136c2bb89850b261a7448e81b71327129c5154577934e264c99f8998803b0a1400e87e9133900761428df9153e25ec00e87e1095626142bb89f5884e47d24c2cdf9153e2614bc88925124e45cc4388a2f13a71a34a1e499d8fc21f9c4ce49859bf22a7c51189a713a62924346956492f70cbc09e4285827a0cbc4c28a5b0da2005c14289fb14461b243a887e112f6298448e8a83099655d44fa4a8392f61b443648017050a1d443f0800f2d4a02bc3198e7e94c310bc1fa96a503d2387c3ac49fb8fc2559c4fd891c94b70d0409e4a3989465ed24c2c985140304f4197801d827a008400b800f003a0d049874985930a2804509c6d10db6559c3f84a01827a0cbc4c286d10dae1b6c36493cd0b16136426d97690fe126e66fc8a9f1372278c33c9798930b288c09e86d10d920d041978751130a280451c873f2119261636886c9027a0cbc2c586d70db626149e68a05a092426c1868fae930b37e454f8a230da21b2409e83410ea22614ab389fb211a1cfc5024985827a0d045118a13130a27ec52d9048930b04f4511832f0dae1b4436486db279a26147d74a23869204f24d0c18110f515debb884d7935a18aca6b8a60836b57ec92b413d9bf22a7c09e81b50d1a288a0dac59b060a37e454f813d0cea135c78e97b7124a249c8bb917310e21a3454181b50aee1294aab822b0fc205f451585a1134128ae2139390836b06d424f84a513cd06d600b8021036a1b4436d87f30d1a136426e8a2b10452a0e6fc8a9f0d1a135c36884d90042005c36d84dd0922129c41187f3036a28ae48e89ef8d3a181a09ec4d71bf23c7409e859f150504f626b8df91e3a3a9409e800f003a03ec55286d70d921dd47b5898d14560354548413da8be16846fc858b09b216d409e814313dd384e252954a950f1b443648017001e02ac5434debac2a0a3c14e90d49bab3acc81c4a11a10241bc7d38937207d1feeb2a89268d5f3efca3044d789ae003c36486af04ca559c2558df9153e1b4436d86a123261fec00b8021001e00748eb930f123a281481b9049051a0a3c82d946f1e1128165088a05289650024fdc42f033a0fd24eccf6520560b9483944d7801e1b24357826513f6135c70f89d9149e285e3da90a093b310d4a5644d793b2135c6fc8a9f0d1a285a570c0d11ee527ee26b8df9153e27ec6fc86d10d921abc3a886db0912387c41493d50fe64b224fdc9fb0d1e288e50b89d88d5f1abc24483350872135c6fc858b09b2005c26d801d1446564c32a834f0b26049c414950094470d3c6fc88291c263a924fac6d10dae1b6c36493cd130a3ec24d9c4a3287a27d44c294b28eab128c92346af9bf22a7c26b834f066a10e4010800f105226cc255956714461d5454197c10d5d26ce33a89b31319288e41486d10d921b6c3f886370a8a286e3ea932a88af080c2528456942f19e4a5f9210936726cc34686ab124a249c8b98871298e288ca1e8a1a936726e44e9933f1365135e1a680170042003c00e833b261e0d4c0a286c904ca135c3688751142e008436d8ee71baa10bc21a8379250d27beb2d91ca93c318ac354477b8d1a53122bec769281d15de4f789b32ac6278226bc4d70eaa3a946fc857d0dae1b243ba8aa50aed15f62cf84d71d5d15de4148ed489af198c32d84d71bd63ada26bc77b276e196c26d84d7027a2b8470d857d0aee57ca70dc6d70d922c763d687748aef196c8e585771c952b863bd8595276e04f426d84d70ef6196c3b0857d2be6118400b8ae125a6087a570c4d709b22b84541477b8ef61ecc3bd859f163a2a0a3bdc6d70d921dec5528e1aa76f198c2c594e29bf337e475352878982131c19d9286a73705dc11149a58caa181a2c5c7a50b15267626c84dd133a269434f81b10c0d26563688017256e1b6c3f984d909ae453c88e913122ae436485f8509123a200c148899522854b0e79992c31e75385e08a8e16a6a7125cb11532ba6564d4c8a8880121e94d4e3fe880b22014cae87f9157100a453a964d0a3211e1ff485052c38a123d22552caa514561da454852bba32606c431d51a7892a12ea52cd78b0d5927ce33a86a8938b04041e5491d8fd229622c5c91d0b1627cc2ce86b7150627148d386d10d921d3c58ec4d909ae5f2472349c58da21b2426c84d7163a4d8426c84d7138949d60ae967695c32b84be249f38da21b5c3c791d7153e2474304877f13e61ab2543c75129f50c56241831493e724948b9947f13f524763bf86d70da21e3c75791d71d4e2a7c2ca868d123a25cc44188d12a723a9c54f868d09b213744f784a5045605f4bb18a870cea5dfa48ecea7153e1374346881f28fe1f8493a891d13e53a962ca8a82930b3a944c25289892e5bb2943c6d7003a11d41a382dea46b19e423e97b29c27135c709906ca43327ccacb8a36a42f240c4954f1d8a0a3c7290ac563097148464c694c71455474631b8754948b18ec84349c5aa0637424d0c9a1138a47445224a2f93723edc51752098cee2a428f7c15f2b3146b621384cc93bb12849e7497b940227744bd933f1425) (ReplayFast.packedGroup 6 0x491e24b95b32ba14906310974113e548e60c18615215548ae08b92d4a44f20bc84b52219262486646e9622a42319dcbd9520989be189483051d189623a928e3c82b0d7946a60568ef8a337137c836518d8b9a055cab751818c46137c83050738fa6511a807c641210d3f6e30a86a89e3b122434193d71d8e087a2e7c7d30b9d3b8e2df81a90c013b6630a954e9dab158c3544ec7af623a2c8754ec58d1e574275dc4fb2ec53ade24c86c89d6724948b997849d5f11f47ed4ea7818a459a752c69b245a003c11a4e9d88fa572a74dd2f52d2521e633e816110f13a56015828f00ae546c13c4e8d8142026c0114e8b8176010c0074e83a2fe3a0622c82209cff056c209958f041d39de0e18a768f9f014c013808a8de31bc4267952504ae1f3c3b54e758e5a0c7c6f082829ce71b9c38787930aba471a007c00f23010d8600783609cdb003cb9d4e6b801e5c52734c00f2335399e00796789ccb003cace4e63801e5682721c00f2b7d2dc60078b709c7b003cb4b4e37801e4c3270fc00f2ce51df6007877c9c3b003cb2e4e1b801e57fa70bc00f27d1381e00792588233003c08c42dd801e0b726fcc00f245537de00794329be7003ca6c4def801e50ea6f6c00f24711b7e00786de8047003c0114de389a25e7a6eec71300ae0a640158ddd04f2378c20780909bc71ba49aa884e9bbb015c37482990056224444b91eb10a2095c20d80909b471ecc3a74d4d8e26373a5f4c829031d2d561549364954b0af470e4a9f83d614e4a82863d0ade15a42f54a999d562132548ca911dfa141c77d4a918a2a143c82f4a8780d60acc96e472b9cbe5f843954a83a6720fcc1404a13942638a253bc02b00aa0242538c29f07a1299e2b893e294a71b8c527476d8e2649e2395c76d0e56390c4078e3094470cb419880ae8edb397c72387b10eda0b243ab4a139c620e14729495f9ad233ec3b48d728edb391c72f87b10e56257c3ab8a131bc637743d882c310361184234846f056a288c6f696b327320eb4391872526ce0fc4be6876c9447378c4068ddc942737749888a13056a37b4511964d100237ba4afce471cbe1cac98882b512be288c509964d1ca639644008e3092bf391c72f872b26220ad414582c314ce39b45298a7112be39d2529c2c31cc63994238846908de14542878e671cd616242c386fb150e5b44703832b1ce60fc473b830d077e28c24afc2c31cc6399433686630cb619a42e18e670df6294c73492c112be39da529c2c31cc63994234846f150e5b441f88e77077e294a533ce471cbe1cac98882b5051600ac5338a7114ee2a1c5488a991d8e3a745418e8c953300ac53b8a87152211bc23483f1058611841d78a991d2a3a0c1c283bf1a992a664038e3095233a6c7628e8b1db253cc9138776950f11a423792e307de593253bce431c6200ac53b8ebb1d022a0e9ca888929e529de015805929e2213c42691eb241e4e549508e8b12be3b62538ca131c8d299e5338e430a1e38f2533ce471cbe1ec49598e430a2a38da531c0572a291fe62b987f894c31aec3204a5b88661f62395c72b1cbd294618e9510949f0c3402e9220949304fc94f4a3f8fa6095a51bc71f00ca53ba517c2c5195528ae0a096529447206c234846f07e20fbc39197ec9427206c37c87d494031cccbbc49fb807a01a40f080ac93df1b0c3f849eb8fa6358a4f3c14f2352278e22c821e842b56dc10a49b982ba08424d9c4ff25f526b6235845d0759269e00780e724811f6e3ed8b59082a2d523edc41b084232da2c5d71d1b451376005927c86ef1efc1bb44db97d21da461c44d9882212f2010c16d287d003e6fc8a9f0c3e00840078df9153e136426d869d2f6e52c44924021801e162c24c8df9153e1f6c26c84dd0cea55143f08021034a27ba00ec42b26e9003e00e800f134e37e43098a9e934f37e454f858b0d1a501c4b9891d91a21ab200ec7e7001f37e400791d114ed003e2cf801d001d008648e87e913cd003e6fc8a9f0c3e37e44d3800f0041269e6fc8a9f0d1a1aac49291730fb618cc54c858b1bf22a7c4cec68d2899266611d86f50072514a4cac4792885263623e957a923b081c48e8a9f1bee3a9a48ec6a10fb6464c80786750d1a162c355892522e62474a034115822a533a4c2c36f27bd240648589008b17003c4c689eb094a265454f8675001e162c26c861f296642acaa2810102fa1f843f38984931b003c3ed900f14ce265454f86750c1655544929173131926563ed800f1d4e18d46f98a62931b4fcc7da8a50930b4bec53347db8fb637e454f497b91a653823edc00f14e25edc49888dd1bfa26b236dc4990fce19d4aa246d78cf255542b184d68da31084ba097908d9311e420984b88aef1a7c70b44d788fa5cca142c7b5106104f677e8f05126e3b8a010c831210d003e09e8347001e263200bc4a52a961854a5e400f944637e40108a01001e27ec50988292145003e00b80210b1604f419786d70da21b2426c86db279a596c8ce8df914461f6c0e0813d090e1b44364800f149e20a49ea83410ea2099c4ca4021802e00846fc8a9f027a45a49044021802e00845118df9027a45a435085b5095608d454f8341150e4aec26b4021827a0cbc5118df9153e162c36b86d10d92136426d86db279a164c344869d0aee4634aaa892522ee45cc0108285020e3e7c51b4285a9be)) (q (ReplayFast.packedGroup 6 0x115e094800d003603dc1c3848d049a292a1c3c129001a006c07b81e501f61a1410286d30d96091400a86dd0492090c10f8a1506aa12b416e8e291c5a0a3c6e981ed125907961028245001a091c00a82490486129c244842f08ea02ac7148e2d261a374a03ec12909da01f406a845703ca26d43d3848906a9079622b8129096a0894b01807d01a203540f280c5001a00541c38fa10256041c77c8a35136e1f7498c80ac870f115c25a807d085a0e1a3eec0d50b2a28d21c3c129044a580c12182c506b61eb43da83870a6f04ac78544b580fa079436c86cb048627dca6986a1232612d421696b9069e1dd225ac07d01a2035406289af0a6d115e03e80d101aa079427680c5095a475c3ee833513ee2a3422b89bf0492578c218887e88af11ec24b84b511a612b422b47dd81aa03141228247136a283c4ed91cd094a281caae96d511a514de4d18a852abe29921c3cf9d05ca3eaa13ad0a7097901f60f284ed13fa01f4214842d143a287c23c8275070e475c4ef897b08af091412396d4870f079427689fd00fa10b450f8429143a11e450c8495096a234c8bb838729a63b445104387943257244ef4275895e12b44ef8a19020e580203ec1e5025201f450c8275095e277cb0181071f4109d603e824503ca40ec12190271c5e38c427689fd02521b2c12483b907e20fbc8d98275110e47ac447893d255e413c971838706b6132482e43878a0a1e443a68d4d20a509d60188251241a0dec379925b20b101f612181e5204e091481d84ed13fa1b64365824907720c0c256956107e201f444891eb04aa0e1c82a407da55e09d4139904f0e2601f497190530a6e3be21c3c3390ee9079651383fb09da0914123824904860ee406a80d103ca0e1c1f883ef0fba270422b89bb138e0b947148950938f091c1248e4b12a311d42d589509377090c0628129001a005405692e313b226ec1728f030f66271a4ddc2431dea1eccb7889bb205d115e12180cf018a04a4006801508ae02b497189d913960b9477a89a9010e29fa4e5c3fb0da60914121903120863c0c957889123d64e548499399138f5bc484489bb8a22282222bc24708ae092412189c1137611d24e0ce2705ca39224ddc0d101aa16544a849af93aa21fe006801f10fd25464e389a3091a1224523841314c921fe34289388fbb1b643658b1c88af1b6436582431c521dd41728e4a870f0354276812908b2129c256838702561e9c1ad8245001a0054121879108ae409477a82c9015a1eb43d2902f0a0a40c4529903288af0b9422b47a7818a26d4a9f8a0e88af091400680150486115c05689510599115e3c882450a0a1d343d6904321121ba452787a521210e1e25784ad2c06129c1218f9d05ca3eac3d6835a83cb03441fd8245049236643ee89af03ca0e1c92b83f5136e1f84aee438789da26d40688245049236644d78129048605f40d289cb0d26115c1d681e1059a0e1c1728951025608a443f91cf0f4e0fc43f089608f4f129c256960306b61e9c7d549519ba6374478191b30f4e129c256835a88af034424289bf092e5c7c11541e589da1f744da80d107f609141248d99048626ec0f280a91382115c0f081a503d2272c30b902d07063f7a22bc47f135e0fec09482450492090c92b9603136e041c1688f9d06fa115a0f2c7dd07f6003400f81e502f207d20f2c0cf09da1f744da80d113760794121824507f60b341248d99135e1b640be81a513961a4c1c382e512a23c1c78187a722e9254639a89af025608a444088470f661e6c4e8438781a226bc09480150486006c77a812b1f3a08a40939177066a234c9a989be83cb090c12283fb049236640e08129002a006c1c28387204a3bd47ea812b1f3a049c2c483032ac240ac0f2895120591f7606294790fba4ce63e98a4aa63309141248685263208840f0930f88b20fba3eec0c528f21b2c36e87dd0db2090c81a82e5163a424a276d36509d9263e2538489236513b651386d90d96091412184ed204e5a3c17290550f4e1dd2276c0d5051604a41228243131e10ac217835f09da1ecc3d697b921122836172902e89db0a2c094800d002a02bc0f681f30b561b2c00686dd0486291c12687dd09da2834816498f81aa0a2c094800d002a02ac9879375094e131c4c780851ba637448d9498f818a263c8e689a2a61f03440629339084e4c3c9aa89bea6eb0a2c22249c582520914123842b085e28741aa835f143e12b424b8479096a234c8bb878d138a0caa3f8c4af29a61b4c12286dd04924dd40ce87f107f14dd6103828b0252003400a80ab132e02146e991b3098e5d3a9b2c28b0252003400a8243048a590c0579365051604a4006801504860914b2180af051a0a6c2a49040a6cb409414a8549205d4c3e2599339051604a4006801501564c3a9aac28b0252005424694792cc64c3e9878f0aa6730314122824300f60214b21979d0856263c4cb848d0442035434289a2a61f09141218b4d0f620d7a4dac9fd01a226d2986c28f1429263e4c780d1132d47d61b19700a1ef09f48fa50e7a61a439c3ff90f6a61b2004403913ca5935efc57c52c183ae2c7a95dc1d715cd465e7488f2a81f3004400380f88fd7062420187eb093a465a943d50b045549f61b79454a4f319fc069976ca4b3416c828880320a5242e33f815d1372137c43a88731206242c2b086510b99) (q (ReplayFast.packedGroup 6 0x416c9c290849cf304ec784828f00561bec003806f00e6405483c93cb27824212738d32d20f139b60ea81cf210a4ab47f44e6ba9b6427a09dc06702760b249a64e65a51a394e405909e9ca3162483c4e4f8b0e426a380c7012129393614f8f089c97416c2a38e47901e4212717c06b007e28b2716d0850516395c72c880f1012428c82d909f016a40dc148904923a62a162658e2d1f5e4c5c84d906b210a141483c92bf028a1ed4476939d23d60b842e28a851fd20dec9194e2d82760c743da835c9c575494824860d110e483c9184e29858a389e407905a9c4b01bc0398b7a9c2f10bc3fa4e0f846608c432a8e808c7319c42f486b10c71380e00580070375224e39086fd057e4b7a085c30d0216224c9e34de788fa48126efc4151425368e3ff974c96ab0b0c5aa49b98cfa26e26ccc50f1d21353614f97f6994f0b0c73c4b4d8d1e4f4a157c2c3055d250e01e8942963b1a7c77149f5894e27d215bc2b71bbd2a460f193ac951b0b246f34a858dea5e6a1c4c3892f5108a634a82288aa71dbc2a9444f858639c2187c44f061d29fe22796c094cb081ca204a53a2f656b2527c4952bf9291ea959570948312347364a358936329a519c4492d7928c61619190945b0b0c9c14a2185863c9250fc4372b0928761248e1694333acca004a13a42a1aa2507c4592a91282684e830d1f61280e501909d098a20aa503c6d90da648f2501c6d90da643f24ffc67f2ed927f614586d90da61e3c36582450dba090c3f9875113fa1fa486090db052245424feca310f0a452a4f4c9ff14061e143f9915493cb462ca4049df8c3e5c82183c7e9060d276e8d7904893b311ec33a974493a319d4bd949cb8d1e212e4258ec4938f19e4bab49c59c56380c1868e4c938311e432349bf893257da4ddc4812a7526de317956a936b0354a5549afa2be57ba4d4c47d1cfd268e7b38f630a263da24cdc0871e15265e0f58442931f079c0f9860092f711f433f821292a3107c59e492d848a091c1248e2b209638b4939487f8996412a1b5c4af06d521de3d683008ccb091c1248e4d1c9e11d232ec65d0cc9209621490f68fe311f474d47dd8d1a2092107c0d1041d1e9e31089f28ea719e4a6b44ed90ee4fb222bc7e914b90e1e5138aa10ed22a32192c6211c1d0b765488e24802b1b4c3658245001a005412180af0ea60866bdc8b4d20820a3c81741e58da61b2c12282432072412c148828f211e4d84785407d8fde47d200fc129001a005400d807d03ca007c19287c904320b7473580f71ec20b244058f6885bb292c3e9832484330c943e4801f048a0924121821907de495c1fa84af2e961f8416e84a7144e11fc1c38a6c85bb27943d393fe8433090c0f28245003e0b34192828b00fa00541dc82191eba3d7c7b08ee10de60e140158257110e22344478851255e1ddc7b28f7123fa4b8c7b3850529e5086609481e5003e0c943e4800d002a006c07b8e6b0fba292c121800d003603dc3e4821908ae284c2764219840a1b4c36586dd0492090c256833514da1054718902705ba0e2410c8fd88fbb090c12282cd0da61b2c6d147d19002417222bc24504860b343a6835a864b0c9436586dd0fa90c9600d800d003e0054094807d1ede03dc7358e5309da41641928457095a580c7d687a7082a28cc4f447a793ca041c51644578036003400a8e6b1ca6090c81a90591ca2091c124847504323f9c1c18a4a864b006c00680151cd6394c2768243206a41647288245048e09242578d9908ea08647f38383148210844cd401f83ca1b2c36e84290fae115c094800d00360ee403e842d0862007c07d87a7095a1f441818245208e1b6436582c7058a0ce4192908b1e0e1dd484c8713268a4a5c84947d1848640d4094800d003603dc1238e53040a092423a82191fce00d41818245208e0a2c7d6805d058e09cc84588910dd247ac74b89a88f4f04a42d5c59906b512d676a84bc88af07942149338870f12bc25689f70fa228ea00fc6cb0dba1f5c7b789a9003e0e1c04182c51dc1007e1218f5d001a007c1c481771ead0e1e1228f5f04863d7414582c7058a3da477086e90e26015cabe41e580fa04a4122800d002a090c00d838713fa115c1fd81e501ee3d747af828f0fe23b844ef89c501550796094807d070e115c1fd89fd001a091c00a801b03ca1fc41aa89df095a27144cb80ab010a4dd46e98e6488af27f4122800d0486006c22b80f7096a38c4b4784ed270d12d6006801b01ee03ec34289fd048a00541219643096a597c50f934b08222872276c205131d0e1e1c38a14896b081436986cb048a00341248243094e1224266932507de46cc4a18e291c5a1cac6e985051bba4ac47234387870e01f40948245001a0924121801b08ae03dc07d82050d0a12d42538489264a0fbc8d989432c8638c225ac00d003603ec12280150492090c1aa835f095a495c1f884b5204e590c2d580ae896b0d7c006801b01ee03ec34286cb048a005412184b52c860a3414d930903d241048ce903f0f62496c40690a0896b0914121968f0f62417222bc24504863d747af828d1ec10e1e03e86d30d96091412183871eba3d7c50a8291051e3da49b08ee0870f2854094800d003603dc1c3848d0432079436580150dba090c1af84571faa12d477a892d03e640b43eb85c7206912d61218245204a0a5c81787b12071) (ReplayFast.packedGroup 6 0xa6c058404d8002416c045908d1ca6042c02690790002416c05b808b211a3fa49468f09274a14446ff951d206d042e02690790002416c05b808b211a3fa428285411e120a7c02c858c809b02dc293804d01634e9481b404d816e000482d808b211a01347328f08809b0134000905b01164234058904904ee3772058c00120b63fa40e7808b211a255c4468851110e219414d80b70a4e395c72c93a92c1225ac80a85d50bc601540a394eb032204a41dc857f2f864b3c8ea953523d10136000905b016e022c8468fe91cae1c44389870f20f2412484d852716aa4ea44b59317063e40dc80a85d51e1247544ab80550386051c1dc94f88003022c84680010e2220dc83c4001816e022c8468fe91cae396415c904905620e0c7848001005240dc026870927022d54516935b04ca41e403880751ee20bc42888faf202a39d409581c30215000605b82b920920ac41c18f090116423414e80011ee202c429c857a8163022c84680b705620e0c784829d1fd202c443391eb0ae6536ca82909e8af70ae482482b1016e0e0c78486bf237e426c045908d053a00047b8857b212a1d6c3c986e91fd200d411d8a0b1b9e24f48f5893529b6095c3db909f06f65c0a35fc08b211a0a747f480b700f201d483c90150a2239dc427853923d6463c7354383808215040f9937880030ae482482b1016e3fa4000909f251a3c241c187451cee4bbc80a8faf1f2629421c1c08b211a3fa4058886723d61b92000c2b920920ac405b808b211a3fa4a6d888710ca000405883831e1102c628282b10a2241e497292cf12d64a0480a40019fd2536c446885104760ae482480b11e1239dc00090a3202a070426592f08573022c8468fe9047a0ae481b82910e0202c478486bf008e3dc4421909f29b6221c446885125de3ebc9968e5090871afc0238f71047a0ae481b808b211a0a4438080b11e1202dc7f48e571cb21d1473b8a9f20291d16045908d0dd23fa401a884f10a247ac49f807f04aa1d1417090950f224a4a35fc23d057240dc045908d05221c040588f09016e1afc84f870527551afe02b808b211a0a447f480b729b6221c29c86bf1ce102c67f48035016e01042a0928d058a4c0c0f991f301622924505909f1f5e40540288f7129b602e44c14701857240dc05b82771e120f6e162838284ef1414045908d052209ac02b851120f21afc02385871ee21b94443888f07b609da372c0b704aa1c0235fce7b212a1afc17293471ee11afe045908d05223fa401a826b00fe221c44782770b0e0f6e2c48a0485735f5c15c43838a0a0dfa15cc709016e022c84682b9052e486c78442b9809a1c2415d82651cae099c51884c126b63dc49d3909f016e022c8468fe905723c242a0837f83e632aa15cc6e521460ae40008851127e1d143c886bb246d0ae60e081c308860f6c80a40b78116423484286bf20b60e0c045908d057241e435f905b106e421405b8f091fd200a472a86e9053a210c824805726820dfc427884d02fa47ac44781f704ae09e41bd83b9087e132c85148438116423405b8f09053a0ae483c86bf20b63fa484281d10a324b9415881f70a4a2d6a41bc7130e1e412484d80790e0f0ac48df46bf8116391c84642b99fd2421405b8f090116423428c80590572416c14f858d906e37fa15cc08b211a3fa484280b71e120ae41c1d037009a4e9c15742b987f6016438884ef03a214640148e550dd20a74048884f109a428c8f5920f0996095c27b92e706f62dec1bf904905620f7421e40b7a10a022c8468fe900820e0c81b86e90b1a0ae483c8711101e416c85182c50d7e132c47688f111ea218c8f5854b11321c1c05b901503ce4bc4221904907720a4495740b7806a08ec0a38063038e176496d92fd077202dc221843d014e0dec12c816305c2032410680f71ee11c1e842808b211a20246c1909e8d7f022c846871100824b9c80a853d26dd0ae6842808b057242322c6c04101164234282850d20f201b40a28e29015d0e0e045908d210a389c05a82ae8643450482442b9a60a0abe404909e81170abc7f4808b0571042e9bd909a811714fc7d784eb270a3dc482d802f151a3c24736810b05160afc15a808a821713ac7b887b30df64e4c71092b90e4e426c83c90490526042a15cc2af1f5e1bec7f4908506423c2430280410a860b24994892320f2426c268805f0e2e13ac15c81451ee24124057802f017208f4034901516f6051c4214321a10a0abc7f4802903a20c8414582c7057e0ad482d808ba06e0e0c8248faf00a613ac7b8808b109e21348f5888f04a2095c12a82e10d7e425413b94ff14090c867d786fb0f6613ac29d8e2125723dc484d90790a1e4df2157cfe9055e001c037806700e601c480a8f0920f241240e180291cf240dc15f936d2d7616348428e250a1e0c8490e92308b1b0afc29f8529a622428a157c58d206e0abc3839084855f395c2c690370a5241e41579049009a3fa473f8f090052074428782bf26da5aec9c5832180ae395ca79808d20b604a41908a308a5314a49d24e7f8a864e922c6cfe90b1a47ec824458d9ca204ec784828f006a08ec37d8e571cb2134438f84eb0a763dc42c7909b1cfe3a042879085270a416c74890950dde0b9412a875b1d2a221c49983bd0f6e40542c6858309ca48948f84e918a7615c40404e81851e4a9273fc1cf03a2)))) (q (q (ReplayFast.packedGroup 6 0x51c02d80b120b653940e283750322008c433803f23d6255c81b40b19c163dc405c800120d600cc2678e571c5e4a7c81b8129047620f2049c093206e02c4a9b90948163024c81b803f004e4234000906b057a2a940a28cab20f202bc05888e30dda3dc417c96172ebe4d2c13040b180ca23b49764093804e4234389800120d60a440499079016224f4955810b212a1e4c727410b804e4234148810b19b108f6013908d000241ac4ab888d11ce54a2085c027211a1c4c148809320f201b4058893d0216427c37f800120d64aac3c88891058a38a482d9085258a40542f781e92ef218fc36685970ee5042e000906b004e423440485c9101642147f4905b058a4b72058c00120d600e4013908d0522238c8f58e8500fe156417080b1021604ee3bc9094821702c4013908d0522000483586e7007247ac12b807f11c63a14389823d00f6133c3b5855d0ed21bc42dd83670f7a05144308135164102c6013908d05220004835803923d601fc373825711c63a14389823d00f6133c3d690950ed6157437885bb06ce1ef40a28861026a2c8a049c00120d600e4013908d05221b9c04982c520b602c447688f523d6226412b8403255d02c6013908d00ca4bb2049c065000241ac013908d028a4bb401c82910e2623b447a88f323d6226449f807f278e4aac17083030f220d62045d29d2135009e0138a8d1e11009e058800120d6022c37c80268117000483580b1004e024c82d810b058e23ac367808a821702c405bc001027641aa058d08501264e1482d40938162412402b800120d600b41498093016e225c42888f329e6024484281c9202a14cc1394093812640dc000906b0a0a142c83c87252a4102de05890490526015c000906b005a02dc47088e910a653cc0489085039240542998e70816f02dc83c80b120920a4c02b810b0b0e09a209dc5c51fd1042e05b9079012640dc058904905260004835859121361c640309015057e5e8c2998f71210a1bb42e290951bca3fa205bc093206e090c05890490526015c000906b005a24849e392af202a0c0c1dc810b11ea214ca7980b70122023c8428fe9038204a4024814b0276381cac6413b812640dc05890490526015c13485451125042e0588320812702c4824829300ae0004835802d0dea042c09d884f109a238c8f5920f2a4a095c9ca837d0702024c2c48273a28241e2049d09f0df20b84000906b272e1564907888f0162412437a823d099e39547d782690126425417187630b0e41e438f93c7246224cc18585b9119e1ef2134d049213628149c6413b81624124000906b02160a4c01694f31b9a421480a853320f202c4824800120d61bd43d9854526d2095c9ca837b213e53449cc410b816241241498057000241ac01685050a16145483c90850e4a14cc2c487b3202a4e641de909f272a221c44782730b0e2812058c2b5016102de2858dfe81631c9c000906b0a52151484285c3213e1be4045c7b30ea101366e682992f59009e2e1909e8003009c784804d211a000495a904880030004026908d255a42140138f090a86022c83c826b00ca1c7c05892cd202a2dec09d8941140a32ac0f684f920b623d41de980281630134846802705923c22026c0271e1214f4026408b804e3c24302852b009a4232013c001004e423437d804b0a764b2a013c001009a02c40268505000214e42b98571210a3dc484a8027206e0a74a7381c1039609dc80a40278ade15cc026853909c6009c824807b0002012c045810b002601d40fe893902e5009e026850500021c4c14b8027016e213c42691eb241e09a429c85250ae615c484290791ee242549738255202a2a4481b4269809a0004058c5af213e202405840b780ae0a5c0268505000209a481b802b0122070429c90850396405405b82778296012c2b9856f127203fa134c02700021c2415d8ec2804f0134282800120b6377481b8277004e3dc417c82691ca509de000884d111e4b144059015213e052c2d7826922d253f2013c0270a0a53cc058410b85563b0a045c0010096395c045829f053a416c516903681170134045909b0e0e416c40780b18a724212045c08b20f21c4402685050002012c72b80b1210a203c82d82b1145a40dc0858f7104ee40540e592e7243a29da13bc2450002012c0a5947307ba0a0418181191b963eba085c0b1210a00042b980b78b5e0aba058c5390099022e292804d80024d9c84f880b0162416c045804d05624122026d05b00024d9c84f827701160b1478480570e26042c02680010096395c72c81f123ee50e484a80b70ae615a42b7814f02963dc431c901504aa539c83c8dd9110d042e04580011cae39641628f090a321444842907903e202dc8fb814f0ad215bc31c408b8002395c72c808b1e12042c82482b90a32144484290792c1225ac2f1953523ed0ae60268cd8821700049b3909f021607c413b410b80024d9c84f810b04ef2024842410b8216022c78480010096395c72c91f725961b0c13b851120f24e8c28142778002012ca1c909523ee022c78480570e26013472b8e5916b602dc2b985690ade053c7b8863904aa41e44438dd902964052085c001002602de0258fcf23ee05cc1ce85730ade0882045c00103da32aa026c001051602dc82d804d206e0a741488f09056e4122026c7091d850006045908d0002416c085804d016f) (q (ReplayFast.packedGroup 6 0x924121933f14760cb450a8015023a297425696d511a612f425d899507f6590c23b8a4b07de250c1d6411d8d2a091412384052a9a591c13a88d3152a04048bb91732daa1a7427d950f280e0c8caa380f782fa55e200dc00d14da26241ad8a2723ae27dc9a98695003e234c8b98457280d003600d8a9b001a03dc1ac84a9023a475c4fb411d8d1a091412396d5124a518207bc487065e0472006c98906820cd408e84c90912003200dc01b01ee1224341811d066a0cbc50a95930b52005208ec6d90da628ec3c787851406199207bc9890392397472f800d090e0d0408e91b2801b2754006801b144e03dc57041c98db21b4c26584c9098a24b4130833514761e3c0e442618da61b2c1228243142a1d4439f968f051a40ba11ec73d211107263c286648287113c744828d1d31047636e86d30952129c50384c513fa27a205bd4372aad02c60e681c91dfd024e7d885371ee5022e96783ec80f30fa41f1847480af1ffc0004053828e016c41a402780b602e441e4001800241ac013908d00a6141428485170a2641e4784908500ae02c455289da80af009c846800120d6014c28b8f090a1241e402b8aa5206d015e02b905b00a61414000906b004e423428490790126144c84285171e1201e40f481ef202a3fa44ab8887111e0184058904880f3015c82d80530a0a00048358027211a142483c80930a2e3c240368513210a02c40a2904925a602b47f4800b12ae221c4478061202a17bc2c491b480af009c846800120d6014c28b8f090a260f6c842405381163c2403c8057000241ac013908d0b3a014c426888f241e386483c852d0b0e162427d908521363ebc9cf9049101e187c306905b0562337a029c08b1e1201e402b8027211a000483580b70a5a162427d84fd210a3ebc02985c5275e3fa40e081cb24ee405205bc0570b42167c000906b01163c240168079004e423483c80590e224ebc97688ed11ea23cc47191eb113224fc74292ab047a3ebc9778f71028602dc08e876900fe40dc17c835905760aa482d9049081e4a8a08ec0570b3e1654045811d1e11050e013908d20f21c4403c800120d6022c784805925da23cc49f92ab11da47ac02b859f0b2a050a11ec08b1e12015c2ca91eb00f2009c846800120d64aac2cf858f028502d67498234811701e402b8027211a00048358547028a14c484290791c52203c404905b213e428c26580b50f6a0d7c81b82e1150a38aa03cc079212a08f40458f08847b0984824828b004e423472b8e59053e0a7482d823d206d022e02b8027211a00040454261804e423414b82911e1254dc81b407980ae0004013908d00f2412414b826080f3015c0008027211a01e481b829d04c33c24045c5471c5901e602b808b051600048358027211a1b9c72b8079237e426c3c9875b145a01147b886ed0aba0e8a045c027211a416c7258e4c80f30a2c013908d000241ac72b8e590022001c038806b00f23ebc7849079053e416c9c0826105f20bc47b88e7501161bb2130d38104c209941c886c30d8a476414182df1bc108f638182fb28ee098c004800707360e4414391d90d9a0b7c6f0828080af015c11e8db882171ea49484093804e42343878e4e80af009c8468791021641e4000906b01263c24016805711c63a142ac91eb0b0e050e84d8793023b09cc84a410b804e4234000906b01263c24016805711c63a142ac87110216412414b83d1210a0474955879121461aec90f85b4823b1c4402c893b127e483c42884f7275e175496c410b804e4234388800120d6024c784802d00ae238c7428559023a416c538880b053e4214747909f21464aac3c89291212a1aec376810b0b69047608e909b0562009c8468711000241ac0498f09005a015c4718e850ab247ac0a187ad04e71de4013908d000241ac17082fb206e0a74a92426985fe1de20a1c027211a0004835805711c642543c9875b0dda3dc40a1823d8f6a428a0a1c027211a024c784800120d6015c37384cf19ae29e414e8935206e1f2c9bb909e823b0ac40498f09004e4234000906b005a015c4718e850ab247ac72b8e590e5a1c1c18f82830022001c1e983d90f4a047484a86ed1ee2050c17e80fa823b0004835802d004e4234373875d28ee258c81b909f053a28fa085c1431ee1015e0498f09004e4234000906b11da251402b828b053e0a5c14e873f0e6e416c82490370216395c72c937f27120c0c18f82f70736426ca35878b0eb6425202bc891109e024c784800120d6009c846811d210a0f44404880f20f2427c82d90a3106e132c02b93af0b8a07040e58fe9202a0e94972843f20920ee413c405780ae015482492e520290476427800120d6024c784802d214629840e0809100ae015402c9049202a280483c410b89ea41e205bc027211a0c0c18f93452091024e05b8027211a024c824800120d64c5c705909b1ee200cc739909502164214407905b2ad2428a085c00120d6009c846809320924c5c84d80b71c163dc40198e73212a042c81b82b300d64b747f485c9213e047482d823d0f56428a08ec09320920acc1bf40b7804e4234145811d206e0a6c82d80b706fe421205bc0932092009c846811d206e0a6c82d82b7016d047604990490217051415640b19c160acc9bf811d06360c0c96783b90e664c1c7d7896b0baa01ac1228027211a2a1c2f78fe9202a) (ReplayFast.packedGroup 6 0x542d9801b0a3e1a0c31f86d91ade2a5a31fc98b0c7e275a2d9c01b0ae216744d586cd07b62a8c2d9898a8d9b04a426784d10ba7021c77f90610e1241ba00dc51f0c46174c2ce897f0dda167434d919314aa12641ed8a7b0ae2102493c801b1385174e2ce86230dda18346b78a748a3f147c36685d28ddb188c313899e8d9b134c26a86cd040619ec34a88cb11a6167431186272dea267ca4f8a428d9b167436645d38b3a1b342e9862313851b3631189ec8ba719ec2b886950dd9147e1ed8aa30b3a2a044fc86cd0cf6126426784d509a2134c1018695119622cc4d588f7120e25b42e585cd2aae147c2e946cd8ae216cc366949f149a1f64383c7d321051b3636689b10c7e25e2366c67b099e135426884d304061a5446588b311ee241c4b685cb2aae1ff428d451d899e1344043851c8ae315c438386cc8e271fd400047078c1218c4383869b23261fd400086d90fd2295a383c6d913e11bc627384e5000e5d4a366c5710c121564259859d099e134431e89f913561b3421094d314be1fa4000953320be413cb8b843e8d93245c2e64639810e133c26881350a3a23e442d45718d2a080c24c8609099e135426985710d0619ec46588d3120e17340ab821f08ee12ea2b8c67b0c721a5410184d509a6232c2b888d3120e25b4aab8609099e135436c86f10c621b244e646f1899e13544c886c98b96200426b46398d2a080c26a84d30d921bc433f88cb11a618e2378c1c10b3a1bc44e146c98b3a1a5410184990c12133c26a84d109a61c1c33d88cb0ae2174c46988f7120e25b436495571486172c2e6851f8ffa070c28f47078cf61a5426984d50406232c48386830c12133c8c646e58f22167426784d112fe1b9439e862d0e07418483e92b320dd1b962d2897687b70f6c2ac86e50f221564259882b0d32167454085a513161c0c4d580870e0d1c26020806d01591c1e26784d120f641b4785858729d24ca4ad247038d061674267949f20da1af452691ed2a0a47dc93547018e7a46ec46f46e782ca0e1a1edc6e713ae0f6c33d870087b727e437389d70d061a6c47e890522e622a41ed8a290ed211ec3818e8323ae045c51e89b513151c0e51480c528b6475c51e43db8d06123c8b380e1043e03bc1f483db147a12bc46f8a5e8e03133c269855f0ac21da4062916714511bfeb4f84ba8dcf18fc37385a512f11b9e23e863f0b3a16944bf84990e7a475c4be8785283a12ea372c6e50d2a1b9a378c9ab0c4a1b32376c47d092e080c26a84d31192232c2e988db10de05f4a7082132d2a0fec0ab81f913551b9e101859d099e135426884d30dce270c33d88c9119625cc47b88fd28fe157c3c986230a351b9e33f847d092e080c26a84d31192236c25d46e58406135426989c90cfa1a5446488db25111b3636689d68dbf101c3f846cd8d9a26aa36ec683091e459c006821e8db3126435f46d38fa621e2366c4cf09aa19f40ae8dfb2d291b2e0ab815f2ade293235fc4d509a21afa360d62b284d1afe3f394270d2258aa332c6572ec5194e41383492d5918fe26784d32bde19fc70046398842135a302c8cd0ac1174e10184d509a6194c442822a8abb174c2ae45df8d26135426887e70bbe174e8e7896f2f091746042841703bd16ee242922e8b5f174432285d28b53075c5964591a1ea3d2414990d48b1b163488b850b2259163628b8511221115ee9fd963723e915c626984d51165157632286430fce177a2a1c799129e51fa29bc409081e100c5c04095851a02521ddc0410a864b820b9c043077605ca1c5c69b071608d2298c71f153229da296c73f010a108ca11879903ba04cc15382a51032205c3ad878300b61bcc36045298d421544342830b0a4a11a42308235001e087a292c20513ce19c227ec6772e4513de9608d6089eb123c11044e388c646da22bc45702be058459c4457980605745c14141828200ec033923b057628aa227c1372cbd00360068e8a87db003474643e9801a47421edc00d1d490f660068ec687a7003478e43d1801a269a007c00d001d0d860068360874b0034b6843a3801a29021cec00d1ccd0e6e0068e6287230034721438b801a2dc21c3c00d1c790e0e0068e368703003470f437f801a1df21bec00d1c390c8e0068e1a86430034532430b801a381a08cc00d02310b8e0068df285bf00346f742bb801a37da15cc00d0dbd008e0068022856f09341c542af8436087422c82918caa08d2143c88929b50a0e251918684f324943d342478c564812122c48d2b81050e901917922b100360a1859b001903b607686850d42045c7414143848a050c123800d0db21b2c3b99097070e0d0c50a42778c3e52ca122c143001a09dc1a68a1483cb45cca404143848e003436c86cb048a079413c8283068e132426287750b360e1c724814323650a0e123882b03c909e60f284cb04ef091c4154275828e00bc0134273ac624324858828f1e51099684782912095098e8eb830506ad098614690d4849343d486482912161091e2d3800c848737acb0a90a9052e42ea05bd159030256f200fd17322ee1a5405b822a801b00343da801e83931fa4000401f801a26240f28a15068a007c36986dd0fe6115c000411d8fce000200dc7b51d0d00563da8dc8801b2a8400686d90da600544fb91d714761e3c3c2882b2139005600d800d14da12644c48245048e))) (q (ReplayFast.packedGroup 6 0x222461b80d30f220cbc68d88f381fa1de475648899b7a4f6c19e80c51b8a0cbc68d87690b3a22246d948f18b461dca475c44b2a75239e6de877d16520f4c8758c370202239c5d748e9865e350a473c0d30262216443889b891c702cc77346c98d922e4240dc40724f114b640d91f880371a0c00d4015802a14b2029c01500a5009e00a8026919f00544cc47cd802a1f32002c0150009233600a8918919700544994841802a210241cc01510712326080817d262922be247838a915309b47ac48978e7e0a92449c0d30c4a242a446c08702692226043813512a622ba442d3d1079521e626f885b10c34ecc8fb922890b741b4428c6bb20c1210e246838a907b0464ad548378aae59d241ac76901aa293a3d4c68d0f51205e1998d428efb1df46e147b78fb2420a3bac68d0ee91df63be87b71b8a1f2c40ad1d71a851e966b68ce10912346cb05824d0f4a40e23e5c4a30cea5ed23dec6c91b211ede5d7862b0f5b18ec3d5c7b5210d1df66e1877d1b4e1b445d747a98932091a3bec77d1b851e9626590268efb2ebc3be832f16521df464d87a50d1e346c19a8ce10f52217449587a68f5345bcab680c5239a36f23d2c32f0d1e2ca43c5cc372982346a3becbaf1652326c3468d432b9245dc13c47758c4253123b9cc9b1a864cfc6e2476ba9120a0403a93228ec71cfc1c7841928f90e2e34193d7043e010c257838b017648b23aed665233a51e40b6865701c20e0c148846302aa0e1a3a2ccaf0ed2036cab184512b8e5a4239bc49922da50f2384c0e307051c0e24a86468dcb5adc438892728c11b6646d88d128c11b3623c97b2878b1294101917722e60f1446346cb86de10a4af1427584ea5cda364c7f503911afe25286a7ac4618fe46d88d12f6d09d600a827522b918e633f84a513fe5564b9b45df88ca4f7a294c4cb2141147643e896d2aae543c3f0817d13250f9e1e883e689ab18cc30144d38e0a139200ac51d0d1a005433c84d509a6080430f933c8a4f1254afb4015802a1472268c4ab0d3e18e475042398d3e0b8c11c40f181c603c401140158c3e0052267c0bb03ee579c01d802288a705b41b8947907a2068c04b81f6889b046c29443db891e505a1b0c171061500561ed8a9708a6005428e868d06c227e433a85de86c3133c268869f09560d84750823502ae003436491cd1c6638fc2938e38802b005428e868d08a629bc4d5863f151e19dc226463f8d1a1a14365863e889b1084226401587b6147400a8a970cea177c4fc956714dd005628e84b30d1a005426a84d30cea4cf44168e5a8c7f133c26a86d886c31a7c26784d11d4212acbde80bb046a0d8402390610bde417a293c52723ed18e600682348bbf135426982030d1e4cf22e6c5bf035205a498f4453802a273c33a8015139e1a3426a84d308a60f6c4e68015139e26c4a6994d713790f6e2e685df13620f6c31c8fb51379177e2e685df044a18fa2efc5cd002a19d44e745cd8dca17342ef46398d22135426886388bbf005426784d513162a3c54e868b0cee177c0ab86cc8bbf005454e86770d16133c26985df0d4e249c47f856101aa28a4247821a8bbf005454e86770d16133c26980c50d7d065e0cb81a107a117361ed85df002a173433a8a9c8b9b005426784d509a21c240ab816b02ca27e454e87030b9a297c48389110fde4d62396c6ed1c1d1c264fc872d01ce0374384472d941e086a384c38324551bb608986ec8e07533c36086ed821e008a372c3db0a3a1a2c2ef89f9269619d48b48a4d145211fc7da8a5f0dca5b9453746e5a5d212ac19142318962046411846c9899e135426986750d911b6633a86cda5ee1732360c1132991114e101933c889b135426986a908a6249422688ca88a713542698a1308a64cf235fc6a5242e1582302c7e70c090f6e1ed851d802a2a721edc51d0baa0f6a28ec6750a390f6e00a84cf09a238fc71c97671c650f3e25582912649015e13683ce802b005402b859d0d7e19f44eb8a9707a60f6a35fc057152e183428e84530d7d18fe4d882030a3918e624f87ef0d810f6e54089f9094a0f6a302c41b1029174e39e88108a3b135426884d30d221f9c48940578a3a262c02b80150cfa080426a84d30c0a241c4658695060a27e202bc5d313ae005402b8609099e1354269868327b64c9406281570cf6158448085cc8ba7275c00a851d151e517c4c5451d8ba6181448688fb00ae18c4304859d150214744d546058cfa015c3188609099e13542e6815d1355174e4eb801527b6031402b86310c12167454086391355147e28080ac80af015c00ac01514dd015e2d286050d2e1ebc36c851f00ae1b9228fc59d00ae2a042e989aa80af18143418489040a1674395851f0ab2133c268949f07d21f64830905f20d215fc2fc80568c0b16942ce851f0ab218fc36689d7131618142e986950dd9181626784d509a6080406986048a3f147c34b859d099e421c83686bd0ade13948fb87051fd6171c850451f904e1c0c28f45d3899e13440e0862d0ba51c0e2cb88270b3a29cc39e87030b3a188c5394703899e134438146ed9356559c4fc46d9904e2a8a366c9d70cfe2a3a00ac0150b2e2a3a31fc59d150116ce17193148ae31cac338451f8b2e2a2a1f4d1f727665e321edc6170d7d00562ce80151501006e247916701c2087c07783e8802b147c2b883db1546) (q (ReplayFast.packedGroup 6 0x272607089c893b7195c2df939a93af43b480c81cb1e51275635694b90269273e86f8f290a16438a2c6c58d258527366f68554939303bc17149c38cb2030a489c9c31226551a4e1d7630c0e18243f08eb4937b551cbb149b9ab0e12f24dac4792dfd26660d1899892271dfcb9e437581c2244a01ac375006a1294351861f0cea551481e90ab29661f843bf817d02024bec9478285850a01421bac0350d1e1a8c48b8375233a0dc4a3c882d0cea195432c80e10046140402894b10c1255421bac67506e926c63bf92fa86eb00d41ba84a50d1e1a8c41687d92142014430486a92a8a24c446e880109790ff634e97630cce52c4492972286eb45a42478675122e1294351882d07fa3b141e5950f1a7204040be82d5106e1a7402886092a8a40f43f0877f25f614042f1802302ca087c0aa865908c60dd419696409307123c32b85bf09ea087c077817692f301b4b7d43fda2ee249427e8da0806b0ff401a8c890c3e19d4aaa893111ba37f45a843fd92f200d41fe898329a61a8c21f882d2afe2e2a1fec97929a600d4351837b087e20b482e841307fa2e524bcd4d312f126aea6b8d7e82331a7c258917f046a06a408c418d8c66014630f9086806f11e463a403592fe245c0e09169041a1a8c2ea89ab18ea05b41b89479105a3fac070802300a2068c80b8147031a219c4318163005200d401b8f0b207241b404d91ec935732244d3c63f2de901ce33a94cb092253340cf869f122e17348ce816d28f2195c07084cf0046182403995792a89267e20694189333066401149918fa6262ea2487e908064fe24c4c19902ca07e24c2c63300460fb4a5149838b9a59941c0830b035e0b8c6f6883692ff245c4bed4cb08c653340cf811b070e1b9ca4a497993be35fa010c48f004125de34689d31f7e05ea4b1c68d2981255ea248fbf2f21254e009800702ed253e01e8ed6928b187c3138baa86431a849c783208e031e1438049438c461f4c40c4941914628ca49fd60d2b9124f630f8a44842b11f410a493b897a10845b749358c5637f446d88d113e5244e077802291d3475c69a46d98db212ea40bc1910a96001240ac4990cf2458a3e1c0d50ed20bb20a9c7c302a617023b2d42319991ce639c87650f351ef6534898c8f4b1fa46bc478b8fd2363a3b9c36308064722330c7e91981194e25882d5091e245c05a823102320e0c330917e816b06540b280b48287050c2d1877282871dcc2cb8b29028630dc3298d1b1b8a03444798dbc828737143b986531a36050c594949f1ada1e2c1e984891936524c6a1833519c2582c3ec824d08321f4c85784cb217d0a0e1688785020e0a0a3c5cda70ca6346c3b98dc516521264b1188d511b2167447f885d108e36cc2cb8dbd0ed203543cd82c10a2e04d23b9c65302862ca46e187730f161ef419e8d1b186e531c43791771a863b143d28c9a8f7b1dcc3c5833d0ee6050c6e186531a362ca46a184a30f4a326c1018b4d020e3b146de887d11024d2c34291cd115a35b4992970d02ca0d8c07889131b211e967da87bc8f17370c3298b290d1a1e2c3b98b290286194c68d8dc31b8a20543d28d42902b1a343c282d113a6503c141896d0ed2041c4388dbd1936531c3848c368f4b0cd4670861f1a361ab4495884728461da46de934b1ada10643d247739b86194c68d89d91b4d194e0a188150ca6121c3b9882727aa1ef23b9c653065e1dca329c81502862ca46d38653102e23a464d86952b9245dc469893b293e5bd46b646539b4e20540a18b290ee612643298c372bee165c6de46538932527c8b38d6d018a11e425d88d90b3a21746d981350112194a3b9c81502862ca43b988e9a80a1ef240ac815069220541998dc31652369c6a188e919361a3c49a893b986e11f492349359652370c6d38d4311d2326c42591691b7924ce347953891d3350c24a8dc311d236f48b48c370c8f19e423e868d0c8d23a66a18b2911d2149c61b48e99b8623a40a147078c3e1c1a474c6772e8a11e43ae8d6c902b23a41978dc31b8a20548b48c370cf224b2474c8151b86369c8b489c7186d20566e18b291b7a20544998c9b11d2212e3478677109524ce8eb8dbd1b8619dc6e2892d9472350a40acdc30cee37146d3881519364844347953d08f254e40838d6d124a24c46a188dd097a0fec9de8d91095a261240ac815124719dc51c4921808207fa478c7f511e2000248cc7d91f1d150e3c28542856f106415b4917891e5622486c4891219244e253842f03420c3a486d193112e533a485d50108720d62483c0f1239924160708657070e0e0c0aa49019082233247ec7e91a010ffe60a8c0707fe2f4a384c6a125d21a1422692d50e123a0a47cc73f0832206247bc29f2bd10bde17882f708e923c63f48d2a912f1954ac8488982da07e241ac16b01de5ef2329c32d19c1050e3be85970ca6369c41a8c9b092e2ebc5948dbd0efa22240a18d1b01aa588c46c885d111a16746d94143975e2ca434a81431b2212b416a832d19c2021420e84bd11a62364b6a889d066609ac44b8dc49113326c6a181070842580205bc497016d20d6594877d175e36f43298da7102a20d42d18dc483b7057c0ed48358a4e30dc44488351a35239e3b48a4e9113123c1c596a11b21194e6de88e7175e1df459488f1111230dc06988f70ca6371247bcdbd16521df45d788e711e2) (ReplayFast.packedGroup 6 0x862b382d52e32007c01991d70d1a008430f8675210e1aa449291770aa23974351960f0d3a32242ca83cb2962190408093a10a020dc42ba836101c9008601985670d4600848eb960f2e3239748d0801f0baa19d44fe97230a0a13ec492892720f645dc43882b911da23d48f5885300a218cc2a385450a72094c1428f0b211e41b422186292a1d1a1e356892522ee32247628d388acf007c33a8dad147234e22a9c26d19950ed66bb84df1ae90a165df8b4724ea320208cc77f28f5007e1428033003e397c72e91a102310d8624591a2850b007c1999342803f007c2cc8033050a007cb8c870b1cba1a8cb07869d0c1200842b386750d0e0ed41b0810115be125c855817d0aa50ed631983710382122ca6994cb299a067c090839d0616118c23290171fd6097c50f8147076a522443b85892a32593c825907b1baa24bc000470b850a18242b3867513ee0e844bf94d302020d8200fc70b050a18242b386750066122c34e855102320dbca69868d06c21aa408089250b2a27dc1b8842b15be125ca58801f0a024dfc50f80e482330a1430485670cea0462385c2850d461c2c31985b48e1700cc14286a3268627f4282928f20f61c6c47691eb06ba094e1bd82e10516096c81c82532a4a1ba4836853f211d0dae215836a8e0b13943828a468c97192ca3045c788fa569a2b7c2e32929159e2b7847d0932159c2b786792e4515e639286028adf00842e397b7124a00cc2b783330af22ff22b7c6a32c1e45cc2b788311cba468433a861f2ee5171ebdb893111ba24948b98033004219d430f85c68adf15bc61e46299a9a41722e3d74d0fc212f41fd94d72c4230622bcc92522ee3b145e4456f93a62ff2279c61f14250e2663496b7177d05e6284907a806f187cbbd403380661664b8c87d9004213cc850803305c200dc28284fb20f6187c84386330e3605d447683891fd500de3ec90a1006a397472f86a30d0e19d4b91892522e600dc3c68da3210e19049d0974d0fc205e43e892fb07f6040436b953d179100de33a9723124a45dc3ec90a1006a397472f86a30d0e1a7430f80372a1e0f2c843817d0202154e9d089128333066449397b689e75c643ec84f3006a4282279c0210c3e1ab449888dd29a61264b638c0d131a354a278c175154e3faa194c04124f50ae6279914109e2017c82587171f620ca484e40338066187c0108199124e1ab20f5c4952d8d06664388acb2d6e2c2a019c0330c124d0c33a87d9214200d475a87d921421f4430486ad126223741fd84bc82f307ac3e84033833216540cc93430fb200848508033210e171c34e85ff0b7e273415c81790ade07dc04c875713fd0ae63ec90a1210e0ff42a940f38a2244ea019c19926861f642e389cd004213ec27f8501210e4284079856f00661dc415c456f82f203940fc81f7058a5712019d08709f61cac28085510d3a21a401985790aa7170c83640f3a142421c1fe80f30d8e0ae63a789fe81e703cc7b9876f0b123ec42c3812b0aa63c2c15c8a8d007e1c2a019d0971ee600cc2c48fb0806704ac78585870ade288c546835d213a41b4847828b0066144c73945c783324d0c4e681a50fb2428484385950c52529482e81e30b8e3faa434c2092c4d0ff6020804b03ed06664e681c10baa19d44fe850509f64d0c0cc83b9034a41ec80b83fd0006018c4344199a68627f427d89cd004217540cc8ebb0b7e421c83d8a05087a280a0ccc4fb0baa0664843907b140a10f482e8807101a428c92e90a0940b14140e0828b01523c2c02c84f311ea214c04892eb004a05e47f54a0383fa07e4050817893fb1a8c2da49cd939a165435189cd140620c401082e10a0a05d47f584fb20f61c6c47683892e1d1c6e2ea84f109e61c6c03189fc871347ac2e4838920da4ec481c4a038d4620c402849cd8d46190401081750d4620bc8438feb0c3a115a072c9cd01ca008a500c421231114de247821e80e714dc03949ff9012423a01bc93111ba319c24a8037097526c601a91428a6f14dc4d849fd800217c480b49b1884210545bf40738a6e2e3420d8d4a806b1f4c6af4021936201cc351882d006a45a4b6c861f13ee533434686a9124a45dc8b98adf2aae51fca8787e10efe05f408c82ef085600741b783f500424dfc97d49f78c3e1a8c416900e936300d4039820522d226c24f6c65726e526c6351882d2db20e84b07897f23420bba4bfd6d907424c8430f868d0d522b7c492917322ee27b43f084fb2a1e51fc4a3c17d13610e8630f8119a9ae2c52039c11902021a8c416803500e60bba08cc61f0d4620b480784fb02320a12039c03522d25b6430f807306c10466080803522d25b64304811912fe0d8634686a9124a45dc1e58ade82335d9408c82858d460a1208cc6a3105a00d408c82ef8fb227e208cc1010c1200d433a836105de03bc07085050d4620b424785d50742087c08c86570caa55e2177c03502fa2724177411993da04644fb43a1801a0e4483d901700ce01c4785904b0e3e48c44a388f520ba214c1d08a6320710d861b087d90d4620b401a89f9a44642821b0c48f043600d433a8609020213d432b865506c227dc3f0860702fa0bbe1778ade93ef1a34354892527fa129475a8ad686c305a41b049f186de0fe24f6ceb52d062bea3b7c7710ede0ae24e6c9cd004523de47b859093d312644f3c4a32ef9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcbc038407fa5364f1a038c07f0b2a01c203fc0710aa21a7447b801f024e273403f931726fe164a03fc1ab024e01fc00f834911ee1d5c4a485d5036607bc0f4908f20ba412c7f59017052a1db20d9c1ab003e23dc09389cd00fe01c4ab383490eae25240d9824905f609820d9c6750edd06ae00f88f7024e01fc4a483490eae10d40f9908f0fb2421c40490a0824f007c4a488f700fe19d4ab38349090e049c0d593d5050106ae33a875710a5049eab38757085e423c785828110fe0a5c489897e80ff2524351864100a101e62de860280e3007c1a483411292121c03c810100e22734033807f2ace481c093820b0a92099c9ea94890f8e423c43b905c80ff01c4546801f00f201c4033834101565b4c2558949090e50c426694d308820dec2278349211e40e4374825880e301fc00f807100f247ecab396d3020225241394071803e01fcab38079020225241a48341090e1a8c3e38071085e52248478f0b052e412a038d6d30b22329ca4480711bb64dfca9681ab09aa16d203fc0790202007c4a4807f23f606ccb69827386920d0472e8f0b20961f1c1498dd520ba0bc4b5d84c1144106ce00f8349068201fc3ab84fb0a0a01e48fd8949090e0b8425594d311ea1334220802506f6097c825907b1baa4dac81c407f80f2007c4a483490682121c03f8e5d036501fe03c801f12920d241a0848705c212aca6988f5099a5224012844104be08644fe908f10fe40e428284fb00fe4da483d41b38202397c785908f0f8e0a5c14f904b20ba52241938de080f3007c0d989490d3a0d241a086a32d4e199c03c875709f615242a297630bfa492439187510d8e1bf43f9932107c209cc4ff4079803e0d240d986a32d4e155c333807905b216d405082f393320d8216cc079003e0d240d986a32d4e199c4a4869d0682121c05996b109f6151cbb185fd1d42596425383e1099901e600f834903661a8cb53866d0cde199c4a48341090e20dc2bf894701260be4179869d04860a046f083eb00f10ae638f84f88367163c0d94267885e10d426081e705b109960828103108106ce00f82b92ace0d241a092530f46099c0d982f901f246fc1324267803e0d041a492530f461b5415c95671292121c41a93d50faa0a04af6826704c90b662ba83608573007c1a4834124a61e8c15c81b305f203e48df82d88367007c1a0834924a61e8c0d984ab094e130414082f486f313ec30342f5803e0d241a0894920ba27f4847904b09f60a544a341b3803e0d2492983411292121c0d984cd1cba3ec47b98a3104ce04ac01f8f0a8367007c1a0834924a61e8c36a81b3090e0c046fc801f05b33a8413242b9803e0d041a492530f461a740d988b10572129c14088e505b20be413242d9803e0d0434e88b1090e086c1808049076e099a15cc01f0d3a22c410283410692494c3d186d50366252424382b905f209941408ecf1bc20fac2dd87d72655099600f83490682252481c89fd04ca13ec4a342b9840a0d041a492530f46121c15c8301058611d417a82d905024dfc1f283e3141d0bd676197bc85b3081416184750daa494c16c836f072e46f499542d984ce00fc2c8837885730d2447241b388ca06cc17982d708d6252400f8349090e13347b989fd1f6204ac78581ed03ce52541f641b385e20bd417982d9003e0d241a089492d0206cc1bd92530f1e1e8c39489f5212e0964371908e84b30b842ea8f73207227f4018850509f6096483d8887241e0ae21dbc01f06822524243821b239659947b98fb10cae04ac78596491886147a0d9c2f105b2007c1a483411292494c3c787a309fe1ca441b81b3207209943b841b385e21194235801f0682121c1db83f90366598c10c89fe876f1a7417882f3003e0d044a484870882276c1db89fe93b7180c2fe927f13b50ede13983b70491251e33a8946941f0a0497d9391237e494c9dc4a0b8a8e1514b5249478d1a1aac492917722e618a4bcc950f28fe1f844a34a0796c2274c5a94a058d8e4702501d3212c3208e24ffc6751966272c62649f7881e106c65a49cdac96559c059497f995a272c6234949803e0d24497c6a31051244e67189cb0e7a32c247bc341003d16f62de87f291eb1a7411a81a90615180623a8575276a1802146d68f051a0a54b17428da05e0a348204877852a412a130c2f105f243149d2803f2bbe15544cc9762849309241308295053642a2429c76f0b23164447b8f29052e4322385ceed1e521c2c876426184c242ea0dec1bd1dd63be40e98efe906f3a8400f47d18d864cda335c66b0ae91f1e33a8629094a09da3c6ce3b20dd1dc6b70876f8c52272c659471b8412478a38bd1d52496180a385c1d11fdd1a1e33b8ba885034754a44942f0502525cb0d45818b0219c2314cc411472312a1bcc67506f232ca2bac6690f8e11d2061c02306ea030a2b3c2d7106d01e6b52926d26fe0b0c17880790c0d147e75d851f2ec514e6161848705e249ca0d5c1ab1bda01e21bcca3919cd0d863198eba850b1204612425386c6056cb82403392a6476a010c1a906f1007e00f8b1b00420ccc019417982f2423a072c61f2e5500ce019801f0c3e1a1a019c0212e3200cc11285d50d46167c30f90870c820704a66819f073a163c2c490171fd6427483d814700c61c5c4a440218ace008430f801f0cea5c6401986a32c1e3974a6b91a11619) (ReplayFast.packedGroup 6 0x251c00f87950d1a19dc49687650c2a1fec3528925125645cc42389d318ba0cc4629876928460cdc62247658d1a19dc64184a52f3254e451c827723c21f84492892b1a6a04043bf9177108e0cc4a878d0902fa1da4b038764925b321c3fd8da48c53251c182862891131fbcaa24629803e25fc19d834d0d1a54e449588470cee28e41a3892d0ff6313c4448628925b19dc496497f803e19dc6e287fb193d25268eb8d28928f1a8c00f83530c5623de4168a44823b1fd408e47fb894a48e22dac7e72d05007e33a801505ea16d45cb801f00e25d245b6401f8cea16d400a82f5172e126400f8b8f0fd2550a00fc5b5002a007c17a8b970f820cc45a486bf16d916d62da88f7002a1fea499c47b08f233ca3fdc0710ff523de2da801512921fee33787978cea1ea22dac2f5002a36822b2c47b08fa2f9217ac2f5002a2ea217ac01f23ae005464b88f70c56273435182f50d59153e3fd86ac83b710040ed42478ed236b200ac01f23ae091c00a8b50848f091c499892512fe1a8c12388f70cee1a3c35582f58b6a2492123c015139a169c03886770d1e1aac5cf893111ba04669a98b74802b13f400a854f128e01c417a4015848e24ac423885d124e23fc4f389470cee1a8c2b281190aca007c4a380711256217444e8847125221ac422854f048e0c0c19a80148acb007c4a3807113ce24ac42e854f048e3164ab6833518950056bbb8015187d091e2a7892b108e279c4a380710cee007c56e8acf048e1da4a1183351599153e4f3894713f9046606a87690aca04c43cb854f023127f649286a30b6b20942da424795ae1a345678499048d0bd617a8c8893ef12b491749e78d462734416862b28ce421a4f0d28f01ed276e55b80db159d273619e801e93071c6c0bb49479306251c00f86770662270e3468499048e316a4c1c94711ee32224a3c5a711ee251c492897f8d4620cc30f80f7251e421a4abc47d17912526198801e928f1a3c33b89e0922711ec5db47db888a41743ed841724c523de19d801e91cb211ca1148898ed2508a3e3c68f0f8d21fe30f94d6903f1a34a6a881e90a71da461e47c78c4247ba072c4a32c21007e00f8d410cea007c5d4862b003e0394bb58c9729a6535c6c540e5803e039459347ab8f4e249c43894348e5306c44c940e5803e350433a87c7003e039451c8ba681cb1f1c00f84a301ca370200fc7290f56007c429887f01aa2df46a487691a9219dc351862b2f2252ec4938a59020223fc3bf85650a9e5a9a43fc01f0e522bfa429c01f0e5201c4676401f803e1ca43d580710cee1a3451c8b2f1396327c34f8d210cee1aac495885d01aa1b9a3d5c61f10a61eaa43bd4d71a09214e3519466906f03549b847298b421ca2412c4fb01ed1f1e1a9801e8e53169c30f892f0e511e3e3cd87718ed22dd23b7c76918b51db63b48d048e531a8c80746e9a4a64c72333c3470a9103de8b991770d3a52c4a8795570cce03da373c131020222c2368c4a3168519be23d8d16818737b406143e780160f9a0a0c141250916f60b586e689e3018c27842538902094a2ddc42313ed164621a88888aeb129c2dd404d8056013203ec49f00f90a1623c82848a9301c40a1451f895a2092183c49b060d13fe24b928689e31c7c6ec407d830a01f2276c47d0e6d03963c280e4896b1a3c25a44d580e22bca123c47b048d0396315903c803f007c07286d116f90bee33c867717e9039669c801f803e1b4433a80e513960bec1fcc5a7163503960728c88803f19d426a80e509da007c34786ab12622374b9489cb07f2169c554401f89aa0394276868f0d5624948b9893111ba467c503868f0d5624c446e9729003e28e45b9401f8686007a276cb490cee1a3451c86ab169e24c446e972907f22d0226ac0e5172e2d1c33b8a3913962e742d38aae87f30d2c00f43b7828e009a072c0e5076e01c426a96d9290a5d121dbc3b70da203921dbc67501ca045c9908b950d1a1aac49888dd2e8a26d423e8b8b072e2cfa072c0e51a710bee51c8dac81cb58a41db94d301ca2c3417d8aae876f58a408b93210946550c1db85a707f11356a6980e486c30b441b0444f81b62bba1fcc62b29ae28e46be43eb881251241f1d16b07c10b8e171823487c311ec4ae43978d3e17341cb80e701ba1bb41718232872f1a7c2e681710e5a0b8c37682ee86c3120c100836309d905c6246817104350bee31594d681cb01c419382fb06c20e5c06a89e70cee13f4aa1892b10ba0edc446859f01c90ede3f48b8c872f0bec6bb8957172d0d865b58cfd1a0e18acb8d42fb80e2276417d84fd124a45cc368944916d10bee3688b6c85eb0bd4ba482fa864f01c41ad42f58cee0bd217dc6d116e90bd63688ba885df45fc23289c31d0501c600f832f00e106ae8ea81ab2ec50b6655a8273a9ea2c52038c01f069201c2130c7250bf90966a448258836743a489b418d9412412a038c67511ee007c2438261125e4f540388aeb031a1d5c30f908f0e7e06ca133c4a72359098649788f700e2007c24382670502129c2668261084e260c2784267925e23dc038801f090e1a8c30f8aeb210e190413384a7099a109c1774267925e421c47b801f1416110472e8547098228c46ea426185021a749bf92f907ba181a12cd3212cfa280a124c7851d7106cea6b8b1283574754b794127965e520456f4071803e)) (q (ReplayFast.packedGroup 6 0x72e7ef8fd303963baa274c04b09d120fe433883f199d1b4662b86d118e122ee1a183510ef1219e20b841d1ab51ceeacd90fe89af074477b43c583821cea11ed52b04790e6e9d080f686db22ec4a14113a99a0dc437640c98706195c32a82350466118c08986ed0736055202dc48305a25ca446983c50cfa120c46988d522ee21c41e5950f2e6e084c02d80d70192135a0c8c437220102960fa80a51bad05260a484a50d2a5e1441181910fc60db443348ab88b64c3a44fc89f117e267a420c6231b3515ee33f857a907f104c65c4817946a460ca4047bb88461cfc8774751884e0dbcb9287512a0e1c8c4fa4789814a46523b8c483290d19168b988ab118e1914410476782fa25c475e88ad2d7d1cee30d89448e5b1d9c48046d1849a312227fc4972dba588a26bc159102d115621b81f48473155c11c43e188f60f8208fc0a7023d0f263f393f92c7d0eae3fa966f00010c261268cc2821f043c052816703e90bae422874312850b7e215889a849f36ac12780750da20b7c1a18c9d187611f43ca8d6f2b72365406c8dc285bf4f94247891701d6196410d8165193a030e07586ed0e5a066c061424f849e0cc4368424f80ea371c34a86d1049e554c1a184991a8e33946b8948122d62652127cc3b08fa1cdc6a34111aa9248ac232819503360e0c16f8110842b22f445591730f0a50f413683ab0d120c4c22a8101079205f411940d989324802046c2030119032e33f8214811b11f424c84d711aa382427f405388fa1dc2002c47d0d2a126425d95bb11a6235446c82eb12f645dc8b9889d01960364a87822d28fe555c0a3805b00a61e243c38309061a2104002884d113e0f143dd88cd107e093c20882a305421cec04644ff8d2a11f433f849909ae5db427f8eaf11a603640a39177004e08b22efc46b0bbd226e1b7889a8da35c1c3bc922685af11e44ae88d51a3e58446ca416782ce05bc011424185ae044211fc23f0482231a224c4a50da10f3620488df12ea23744b888ad12de23043f4895d089611248cc88c9079913d6a13896909e9174ebc287e70c2e25bc42285d2910b237c20483e287c30f84a2d47ed8cf641ca1f0d50907c10b8e34f82e28f7b2e543f78bae8f471f9c5d7445d88ba10148f3445d96ae10445bf42db88ba0b6cac94793a43225d23c7c48d2ade05a41e8822080eb2ec42d180748ee35adc20892f48dff5bf4b7a4639922a258227ac60d2d950f0e35e85830bd50bae33f973685831fa43de423da7620c020c3c08105b904fe311907c82635d6473e919680eb2ec403a8ba91766061c098877916ea1dc409f8ab501aa0b045a8933f16fa167419a8ba30eae08f209fcbb306762df43c2831521222cfc92993db069a4d6c26587a3027e49b45b1413197662ea41a38ab507862d441e990eb167e040417591d716fa04c442b8859115621c4475919887872ad499f832f16f90bae06280d322ce2cfa160c3d30785061e0c382c1156a2ecc19782eb16f912fe0698131097e26ea175c785267e2d44875858f21390b061a3818797662ea43bc8771212d01d631c8bb317522e7c5d8818700ea0b045a8838b091e5c22160cab509321a5499f8b7d05822dd43b880d52c46471444288d311aa23643bf810122ee45cc451885d108e543caab82eb026a1e3c0be87e1053a581c5b142c1956a4cfc5be84ad065a0b545b1919f11a623648bb91732daa2274423950f2aae51fc135817d0fc2508c3c987e7083e050c15289b701122e8a0c3cba9121e1de43b886fe80eb2e545cf818716a25c2455a801b16fa1e14b42868309ea0384062885711a6252c09a81312a9a26d425e879900f604045b18b8b07f61cd498a825b074601d41664187956a2ea45ca84990d2a26fc5ba877101aa4d4c8e2888511a623543c18781020a040c8bb9173114623fca87955705d60b040c387ed119d26fe99f8b7d172a5a2c469954d065a2d8a3b2c37522cd1bfe41590968c7318e45d98ba9173e2cfc5d8849908fa57dc55a8caf16ea1d945a893eb29a62df437f8bae8ecb1a5439b833116f91bfe3488736876f543c1db83ca8c732ea431c8b9f156a26fc59f46398c722ecc5cf8b3f17622e5424c847d27d61bfc5be463997522d4431c84a5173e2ad4afb8b3e8c732d445ca8bb3173e2cfc34a847d0c721cdc06d8b7d06622dd20b8c1710dd919163f08a7e8c2b1854346849f0fde1d94322954491d319d44f3858b11d2007c6de894d124a45cc6e089d323ae35024f3c58b003e279cb2280171b79279e4f387fb0b16325a4f3c01f0b1636f2474c67511d11d969f981850ec923a64f3858b003e23a46de49e78b16007c6de894d124a45ccb1f8da1067a35024e6c24d135b09b481249a189be3fca4a6c68b1fb5252623d97b2928f109c99d493d830a060c56a492d803e23de351893c85e30bc44d6462985b627da2c5c58b003e18ac259862891d318543f38eb48f5311e43d447ad9252211430a87e70836506a314c6a311ed162e2c586288ecb1fbc4a64629803e050c30a86a30c52185435187ac8c5320a4522460f91ca24aa2c5c9470cee007c34686290eca24b4307858b0c2a1a94492917313a64fcc4a4458b91d21a3433b86a313a625cc468858b0d49183e6cb860f1b4925fe4b791cf234924b63468677125a18543fd86a518ee5984492492d990626846bc47658c52) (q (ReplayFast.packedGroup 6 0x16ac21c960b197a1dac1e784cb04850f3e0f381ed079d16ae3da950089a31c2408942438f66090a232c0d301a233ca226c11301b2015c34686a1089a355c33b919310fe352a226c7090c3e33bca628c008227044c1f3c549070319d417d411381b2044c585838116ce258c59a43818c561a34188cc0d298a33ea089c0d91716015c06c8d5f11d2044635084891236113445840d980ae03640888305021e35bc089868d09461abc41141138fce1e92088c0d900ae044c188956702210c46089867909460c441bec07112c10c46188868d022619e41be81430c265354b1f437d95de0b442518371033e532ca6694d30702118c22c8101161a287ca248ae328d225c2188c11309460c441aa85488623128c089831102860d5633c88ea8623044c251867906e2067c1aa8437062212bca6790a506fa0e743f0809f28ca5512188c68d0622187c3a94311a98233f2089c1130956559c1f34113984a1d740b6956f0caa464c089811d0285044e24694cb12fa118c50f835481b3015c06c8113060a1ef447482451849044e06c805702250bd620796868227044c5cf8113062201c42d54113890a044c23282f503362cfa232c4ab07cf050c251868d284e25bc8e786a1136e08d21edc19b05e90e1e25584272cd65322188c3110285044e089859911d10c46251870f0cea2532089c8e90d4620a4089824baf2224948b989d31879066e342932509a20882089c4ab22d23c341ac40d981b2015c08988e9060a2e7a089c59b01b30364088c14301d3184c33c85b481b3015c03880d90c3e19e4b4194d70fc234343948d0481b319e4346861f0d5253144938871286a2ad202bc0d900ae349a06cc11300ae092c08880d901d235bc0cd81910cee302c1888c0681b3092c088811300ae166c06c43118c261f9c40f41138b4e092a088c05704960c4408881128623015c33c80e9003e23a45c382fb8c2616d20cdcc050323045c3509549245611640ca819b07a20f9c177838681b334746b7847d0d1a1cdc6b38d6b1aa2560406c8cf9068632ea061c3db27ca245c0b286590185044e6b4858b171504460768c0c81d3166c12540578496015c08880e90226032417d80c9021e2fbc346944912e623440c88bf70c26535a0c8c0c9062218cc0bd8bf28227044400f88e916f21a2c3f388f7133903a608880e9021e35bc47840e9803e23a4074879716f1044612289c717f903a6310860b16f1015e12588c900ae122caa4811108ca0274074825f0b425a74a7b830080af2324064810f00ae35bc0c8405788fa015c464810f0d1a1cdc6b787f50f16000202bc8c9021e166c08980c91ade23f41a58be717be58fc3f3840912de2304915835102fa015c5e548fd88f60fac60a8951125906463fa84b30d4620b4ad788fd17ce2f7c3f38951081206445e548fd87d63062089c1130fea00043f487e71b0e56041a588fc82270d2c089410f895e0dbca67842b033a58b4360810e925b0d445e841138226532c0cf831102de118c22c80a50c120fec36b481f8f0a207a3c5c7e70f1523de4b791cf28ae48aa464c4b30d4620b42cd892c907f274c6cb93f318691ef659f8397175e1e549158b950f7a05f446440c9a33a51e407380dd01910c46089816f0226067c04e81f684970c44693824b06222bfa3cbc8f72a9d092e18889bf04951b6e30986da84971e5c5fe824b096616ac0a1955f16f91e5e40a8cec8b9b23dcbc0431186222c2c18885cd0a9220fca00893111ba12f42108b8a8b9b0c444fe8797096649c48d388db11a217323cbc311096649c43cb8b8a93fb0c44606867922ca33ea4dfc07102861a2c33a89bf0d5223de47b892493cf19d41ee920508f62ae24dfc613028526de0be94a092d319d44754961828623aebc0870fadb62492188c3110e1e092e8ce865523264d2c33a947909661a8c3ae9617105a0d5421b824b2c9e57ac00091df2ce25d24682470f862223ac2a4870f07f612f446988f7a2e62672475c49511d50c4618889608b5716ac00f431189661a8c416831111ed258625986a3092a20b4475807111ed23ae346861f0875233e3f788c9a7e62454aa040d9880a0362125d41f0496287245dc6792ea920fe24a883f181a17347da89252cc2354a41fc68b0c160f72387c68b092a19d4305968307ba1f843f790a51831173627e87091ad110eead7867524090f7633c8de68623007c2e694b5003e0dfc0d7838085af1224b0542a3892e014a0c9c82903250a5625693de849f166c127427184e20c4438782a2849f0a54127834d19c9093e6b88295049e0cdc672424f8b4e20bc127829519ca0d0c45d97071da60b5c2098daa85af0f746d58d4709321e5416b4295852a10ec1a38d1e887735c414a843b0662347a21dc5a70516093c41f8dab07ba1e5424c84792e66234c6e38d47042a36521eecdc71b5632744f28d46852b169c17087792e0e0f7419d82951ae20b84b838779049a20a485e429585164d5c9ec819327ba132c14a43dd85c25c1c3bc828b049e20bc0e0883f21f210ec1ee90bd049a35c21eec28b27c24f749ab900922923d340e1829720420f7486b415588b60552433c00b000e06fa14ac86711920a5414f8f1e9193434c1498f4685372324467829905363d1a467cf27053a43ba464d0ad216e0a7c78a48bda0fe3c0c0e88fe290cf43bc7938297218d) (ReplayFast.packedGroup 6 0x39e0a484a10d1e1f2c61a8679032e039ca3041978cf2272c594405b80ae0364002801500b600da0a4d45f0285016e12d805b0cf21a3c0a49335175a1aa4bc78925079e363a0a4c6790d462514124405b8942050ca2f8c3517ce2cec16894f50f0a274c60a87672bc100de64c80371246324201bcc990c3e050ca2f840d17850056002803700b60d4c00a40dd8c3e21da00ac0d90cee015c0a489cb0ab2005406e83a082930d4c038814917921a3462d94c115bd05260388559002a10d48ce816d28f2031492684fd124a24ac8b9885d15be128c3ee877f026a01ec0ff81f50bde596a02dc0d900b6001401b86771246128430f90ab2d06535c0be87e11326365a02dc0370cee036402b805a81bb12143da93d4806f001406e835301ba111c06c80370b32065cb708148832f4674339814993962c9a06ec005088e03640a4859b1b8210d406e84d081cf249c438892522ee120cbb78213018a065a06ec37102da51e406e80e707a2266404b81f48293001401b844700ae036426a81c10cea01c4250868f040628e42ef89cb15ee187ca3082d10906535ca5990ab124a231c08491730291177e30f976b159116ae4e58aca89ab01c4351919d26961964a3c924d2d4e1b5492988290faa57b2223c037088e036402b84d50cea1a3c4e5861f0d5224941fcd173024d00de00280d900ae00dc1fc458b92ee327a01bc0370b360d4c3468c950d5e274a01bcc97269616d40388adf18b62f24a638871006d159656f855598b61dec5e443f981b2015c1fc84d58b32007a1fcc67500b7187c1248c9e800b016c0a185df05f6036402b83f909aa155464d868f025215942c58c37040607045498005068a33822c5c68f0aca346cac08c368acb554c68d84950cee5d1a2aac58b169619dc0a1894906962dba26ac05b1b4d0fe602d85df1b79096e4748ba480b7096c1fc80d90bbe0bec02d84d50b5619dc4e585550c3e19dc34786a9126223748cf868f0cee1aa449888dd2e52159423e83511795159633b92668aab187c250868f13cd135600f85550b4e19dc4e594852f65016e12d83f901b2177c17d864700b60d2c33a85652f65016e347801f038201c42b29247158a13544c0805a8c8f007c2aa801f02da128434783710cde19d49238b2708a651e430483d11426025c0d183fb03e90fe606c825b07f20bea2aad5530a910fe633a861f2ed60fe212dc05701b2177c3238c972c8a15545e4958118b6122c30f955529ae1b5c4938c7f07f6107c4388c4d04b625ea2aac01f0c3e1b6caa985548db701c42aac5550d59191e02b8c888c2b19d4ad792668bbf166417d45b58cf22f222d5c34b0a91155649888dd2e52316a1eed20507ba244a276c8e9169511566868b9f0f5630921bfd5eb27310c9e4748b9885f703641bf805705f60c9c22a84d10c3e30f433c96e289a3187c2cd96e1049111566d6861f01b23094206c67904910dfe02b80d905f60c9c206837e88a31a34276440d892a1f2c3238bc686ff015c06c87cb190d0c9e193868f081a0dfc122955311d22e945cc9539126223748cf834316b91036193840d1b4e1144a3c934b018a371468d88e71b79114630f84a10d1e19d44f99205126211ec46e893a881b1034223c59b003d0c9e64d832706ff554c1bf4327864e10361b8816d28f2039c06e83d11332025c22a8356864f187c6448327123a236a1bfc245003d0c9e24a9623097a10845a042fb864e050a13ac6790455036606c8d2684573accbc0419782ae08aa052c36f091a05b4a3c8197014908b633c84970d1e2494493917710e2456c13a822c8227467432d816d040a10d424284a706de0bdc99d40d98226015c06c8c6706fe0d4c30f84a515fe1a3c17d8bfd0cf25314475840c85f71a3c21a8205233a196c33986a929ae249417d8d2e86ff187c1bf440d8a9233b21bfc435090a1a8c1bf882927aa0d3482e8d2f081a32ca1bfcc671a921a3c57f86ad124a45cc2238bfd298a0dfc6764447a33a19cc22384a729ae34ba223c16d2f7a03149a58d41233a19cc32d82050d5a24ac42e8927114610d409a807b03ea05f4855887b08a2111c69787c306de0bf4676437faf0a1522115c435090a08ac116817d020207d40528097013a11ac2aa8e6881b3187c089805701b20dfc69c8d43092e23ac3398679233a2ff21bfcc5d0db6318a06cc11300ae319c3478d39092e0dfc24b868f06e205b406c94792aa619d406e80e707a233b44cc809708f607d41fd8a1281b301c406c8cec84b7096c0ab933a889b3accaa7437f87ba2ff2089cd2700ae044c5be837f18cd0f3e253836f070f109c9ef437f8d1e53d469784a706de109c9ef827885f7177c2ba411380ae34e45be8c6701d31a3c49a40d988f619d4933405781b2015c07481131a46559c0cdcfb511e1044e69c84ab2916559c21a86a310520d3cb1988f081d3044c18280e8822703640748d27022623a45be41138d46044c3be8b7d0c2a34bc0cd8bfd0cf23b644758927088e57320cdc38706fd044e242807103362bfc5fe8b7d0eea33b2074c0d900ae34e206cc0e9060a036402b8d5e81d303a42a4811300e23ed408e424390524f52074c0e901b22c2a074c11301b21134ab3824305f6050c0748c0c85f7044c35188291215090e1218113089a559c0a185992dc20bea121c44d02260364268890d0912)))) (q (q (ReplayFast.packedGroup 6 0x8b413d91d72a9235bc3ca84911b3e342469a83611af109ee02b95db1ab108b6345860b03121e54915817d119e35dc67e94c327d906d6345860b2aa217548b993f317de169c41f418b8fa6100c1e44189a3ae015a02ac05528c105be0c488ce81bb1da430786a480b7062c56f4055af121e6a001c37b0006016a026c1071f2900762468437009a0b0c99d40038232015400180a502de12cc00e91d701ba0cdc4dc40dd8232236c46880dd08a6182435640dd8cea187c7878c9a8007475c00e811900aa05b42468003086e037463f91d7003a05bc30f8c5b09264884356404d886e12341b79245009a5a24afa802282df00748eb816f067632220b7c01d23ae000c19a8c8881bb0dbca6e851e814b10ac052401d8c3e015408c801d0d1e046433a86a901ba05bc492401d836a0074aea8158803b1a3c08c86750d5224948bb84a52a8a543c3f0817d003a26aa0b7c36f08560a520b1d7851651056623d926680ab475c02a8c5b00aa05bc33a8bed15f20cec6868a250d1e0c0c11686aa80ab056430f816f0cea475c56f833b19121a3402a41598c3e19d434786a9126223740b7815915960cec9a98c2482b3187c33a868f0d52249c438892522ee05bc181976f2ea2035c0ac898702c5056619d868f0d52249c438976f01ae5d4449291770606056413d848324cd09ee5358026836b0cec19a800282df04a430f8003036a05bc13d868f298a19d4354892522e612a408c978502865dcc13e8e0c84f719d40b780030d9603720dac67502de1a3c354893111ba06d49a9827a836b1a3c13d923517d9062ea628bc882c70564013d50f004e0f2a001c61f02c6000c0c581b5163604640b6934b2f7a0cf4b0b877900764b24057854720fd06d60c5867502c6000c18181191636121421a81b50d1e2b2c354892710e20f3c4c38af907a2035c0ac81571bae0dbc58a849d2156009ca5941b5a3ae2b7c0c5c163000604640c58293036a19d44d541b58232123435181b4852705b4246836f0856375a0c5c16303161a3c13d84a9023210d424286a32cad09ee61294c51a19062e0b1800300f6475c0c5816e836b10d4b3d418b823205b464497bd018a27520b7d1d70aa9058e30f818b02c60464aea84b524ce107c0b7418b8232058c0b6848d0966000c8eb974307f6561c1b78dd682c7187c30a868d23ae16d402ac49907b9014641b8bc118a9000e30f80510232000c215843507f6475c35180550d1e058c8ce86730d5212d4668882d1e16421c31984d101122c6a0b1c0550d1e0464001842b086a0fec33a86a912622374b8894d71e25015608c8003086a0fec8eb9743191101461bd8119000610d40a1842b23ae0c0c351882d0fea3c2c000861307f60704843899703e2405c7f5814700aa1774014907b259e412c1e3871d04f6224444a88630a96058c0c58679036a0144b238cbe80a31a2c33a84972156284c0c48050836b1a2c0da86a9124a24c48bb88dd2aee467c6bf41b58cea1aa449888dd233e32220b7c47b1951014623d8ca28007000c35180512c7220b2001c6a3000605bc24284a92c6905be0da860923ae05ba0dac4ad00061a8c1af84852c69000e8eb8609067a000c0b7c1190d4620b4785905d2b0e05bc0fa817d0cea1294855416f8d1e04640b7816d0cea1aa449888dd036a0a7c14c908f26da40e20daccd126a60e82001c33d00050136105862880071a8c416905d1e16583c08c889b0c120c0c33a8003034a1a3431b8505009a334414983190532412c8479039063a0c7c29995951f62427483d8dcb1ee5013624c843a800741747858e5d077218241bd811903821a8c0fa9017036a11dc1d483a7214240e4379802b0532013412b8505110e222c31b8865118a1754001926708491346492893122e62374a248c7919fe4d4c6ba41b586de06d400e43a1994a328c4c68bca81d303a4038837b00b61a8c1d0960f09a24684351863b0c3e3902268c0e9081a15221d0c0e906f60cbc02d411981d20dec02d833301d2122c1bd805b05aa1a8c414832f02321524b07840d1cba27da08cc0e906f60cc402d40e981d223a41d0801f0c3e046222ad03d2a8a52ccb6b90aa870f007c4b484ec81d3187c07441198cea2d4425287a32a8903a6074867507420dec02d8b510d1e1aa4492917722e6543c1e5955702fa04043f08119173e18549a495ab0722134433a94d7172903a6315838729ea1154074838688ab0e1c08c84550cea4d240b494b5094a0dec02d90ab296655140be81010fc256ac0118d7f09a312b413f89f088ab0e1c347811908a90e1e33a81190742270c644411982320dec19e805a82330e8426888e90d0e13f4bc0893111ba2d441c38119173d0e1e26888e90d0e0e8427e9781124a45dc5a89577172a0dbc1bd805b095a0e1a27ec8e9003e2eba18dc40d0d910c6672e829f052e0a7482e904b20720c6c18c44d58c76187c497908689a31a8c2ca86410c3e20a48434447ad6a249a098d759026239f46cc8e6e86330c64510440d8baa0472055c06b01550f46241867904250f3ebb78af880f301e42ff43a186f6475c02d438183124072133c48504cd065e5cb80e78cee23aa02dc0050702036201bc8d32ae500160028037002a0d4c0a14037800a199c06c8015006e248c6e2403780ae03640028015006e016c6de814901ce34645f386791471) (q (ReplayFast.packedGroup 6 0x286430587d3067a0d3c63382991899062e16b8c7480b708c402d80970286000c06b804509121f6456f8b0b24463b240b7c3cf162a0a2c1268419085e582c857405b812e035c118804502de050c345860b298a19d41d4805a82df000c0cc40d780061f640c5823102de01541d383190c661c1c319868f0cea187c4e5908701b2132c19a898905d6035a18cc18b012e28640a1418b800608c40b78489008a31d430f818a85d74ba48e680e3130905be0b7868f02c60bac0c4816f0d1e058c04b82eb00061f6433a8231187a16ac30f977317fa1f4c2178335071e2f62175c003298230320b7c097008a000c63a847f1792187c0b742e58c3e0b5ebb582e482c7025c16b80550d1e5184492917305d6058a16bc097008a000c16b42eb904a249202ac6750462011400182eb00aa0c6430f8c8f2ed60cf469e43198fb21a8c1b68d6280ab0bac118831f0cea000c30e87d906321a3cbb5805505ca1f4c50b40558d4601541b6c7d30741015611884890006036419a960b0eae19d430e86a5125621746b98cbd0e7a015450694b68633000c118831f008a0f4463a87d30632055c99297bd0d0a0314346861d0cea1a94493836d192d0c6618c834f18990f46001861d04620c7c0228c750912062e351882927aa062a175c0971646025c30f8231008a000c1d38adf16161a3c33a86a5079e24a420c82ea879f0d3c57543a7812e000c91187d90d460e8641490a0863f187c022831f0742323c34794c518550e8618f86750462153c1d083a707535dac19e8bfc874f01145e443a18cea153c118804500060e84347976b181a1a945fe8c3d12521cf4422894308320cd45ec43a18a9e2f2218fc097008a000c565848315be037458542e5867a036206ec67502c2037214fc29f17750b5e5698189156d0a7e3bd8ad282df19d40b080dd0ac9047e04487410a41025e30f809681bb1a3c22386a8812f025c1a98230812f08c400186a3012e517c244867510520d349ea82d701ba1a8c414959f29ae331a06ec6a310521de4001895f212d035e6b980dd1ad1025e0b7823100061a8c41480d7069a10bc0d284a727aa116c19d83ef1506025c69681f481af000c08f80d70312264460c411f846205bc02282e5085e069408f833b053e323a172c003031631d213dd4d717fd090e19d827a82df08c41a9816e8317264463f416f83161a8c11882e5063e12246e2816f0486365a0c5c6a304620b9419d831f0d1e12240c5876910524f54a078d4302de34ba18fc18b04620114346833b063d037633b80dd19790c7e64f857d18cd062e118835304620c7ca2f8dbd0462000c1d082310d461224a2f882906764f540c543a1a8be35a218fc23106a60b96001804505ca062461b804500060b9450c831e871f1064126873f215e4f74878431f83122f22172cc7501af04a406b42b788321cfc9fb89d2853310641e440d7981a035c6b942479aa6591c6b642318462343430f8231053219d4172804500061a8c18f8b1b006a091c06a86ad1912357c49389cb114622dc15b8d3886730ce4668436d89be523215bc339056e3342172c61f0462011400186a30cea0c7c3ec803521060db43198c890d1e1aa449388ff12120b946ce436d8d4608c400180350fb2428441990830b6218da18fc23105323682172cd5f09be1f4c3ec85cb0ca215842af82e5105a447492f90be86331f4c20c874306da0e3a123c7791066091c3ec803522a508c618f83190532000c11883830cee125c347861f000649bc6ef4383800633ea118c933046233ca18fc319008a0a6462a86770c3e000c0c88c50863b06948ca4319863a0c7c18c43618812354a18cc319008a000c63a847b082a0d843ec861f0fa6416484184310c6631fc647957b0ac65e1a1b0cc4d0c7e136218fc67712910c7635f831c8463187c33a8230863b0a640228003134e31b2118c49704610c66022847b0006274434686750c3e1aa449888dd0b9a5bd463742998b320a643518831000600d4b874299af6e27640228299092e24c446e800324de12ea14cc93111ba0a62157c68d0932284a14fc58b18cd0a6600196f518a10a56b6689268527105427940d78d1e19e43548249004f24948bb950f124e21c433c848307a25dbc06b814722ee080c252823f004d09ee12480d884631a3c6ef419188f21a3424c8dde82ab300c58294c719e1027658d819d162901160c8809d00061a8c8eb805702aa050cab3819f0fb220b44be816b055e0114935422d801605ac26782ae82ab3ed40aa418b9a82062c6c541558c161a3433a86a5124a45cc9f9963f1a5d02d697480b5032a20f41c140b5896208c411a8165016a197c0aa4191832202720c4d6b710e2249c30f864b0da5027604e868d0dca062204ecfb5045a0274ab389df181d0276350822d23ae19d404e868d04f612ac30f82350d5205f449289112942050a13dc675181e050c4f4860b111108b634691d700ae126423c86d8836b4fcc5ff419da7e645ac4da409d8cea475c02b81b52d6e1204437887122e62354493859b045a500402b8675013a126413d84b9232606741fd84110d121aa4304861d05250276a658491033e533425c83fb0d1a501caaa87e10c122c740fe809d0dd90a4e3c481fd014e334a13dc9b52e5234020dac30523ae19d46b78795036a307c5fb8be707d63052116c3050006) (ReplayFast.packedGroup 6 0x4404e80d901ba04a42a4817a81bb027407380dc832b0654008c0d90022062c088809d00ae19d43d48d388023027406c801116f9065e0af87a706da249a0cac09d01b217540cd809d01b2015c1728b3282f701145b28b33102a2dda073c00516f9037604e831b1555027604e80dd0b32062a06ec09d0d1a1e9c06c809d031603740888057124e21c47db824a81bf249c498887111ba3edc75b8c2481bb027434687a7013a062c2cc892522e6036402b809d1262237475b89d31b59027606e809d01b2037c02b40dd81ba0364182827681bb037407380d900ae07ac46a8871013a03b6b5b8b3e81cf2e7c06ec09d01ba04a402a854901b2015c768812900aa152406c805705ca309206ec0ed01ba166c55a40dd8946037400f80e7165103b625180eb800a085402a409d813a04a406c80ed01d6050c25180110222090447540ed81da0364008868d00ae065423c91a711b623442ca817b174506560088b9e81db0364008809d00ae04a400f814309463b440cb40ebaace0ada04ec0d90d4203ac04e84ab116208d4b33811b156a0654011883500a9027606c80eb013a15240228ab4813b036402b80ed013a3ed455a436d9212173a06cc0d906ab166c06e40f18826490206cc0d901e2319a06cc0f104ee0d542cc80d886ab128c1c3427787ce0152073c18b01ce2ac2078c0d90b3219d400f822b0285036606c80f1193d085633a837c81e3036433a8a3918cd03661b68355042a28642a481430d1e19d4355892710e20e0c5fe868f01b2129433a89c11a72122434286ab124a47843bf82770202154434e882529521cac43480f08707015406c8fb729822d921b6c67513960d5657f867514722cba10ac35506da007c10a8a191a7d085600f821502850db600f810710964cfc9ff87e71b750d5600f8a1916510c9e45d8bc88023004402a401f803e01c402a432380aa000c5c5431fa362000218dc54900a90c66a2f80dc81d303a455642ef8e4e0fd2008c31902ca16f4177801106e90c6648b832308c6123c10d8905043d0bbe350816b02ca16f418582ee81e303c411042fb97c2341a116d4cd12fa067c11642f785a23812111d26927c2088a0dbc069036d0bce93493e104390bae6bf87c7173d0b962dc86130da5096e0b08fde84931954110419d8fb218ec4d841898d161eb43d340ed8f2a1032075c0ed01b9037e0c48b3e81bb03ac19d819d000a037c50c80dc842b19dc115419d86a603ae00280dd0316129407580050232007c0c5819d170a3b445d2419d800a046400f818b042a06745c342158cee1b3406e419d8cee08ac06e40eb972e039c17240dd81d60cec00280dd03162d2433b801f1696112447540eb800a03740c58119168a2d1c00f8ed11695037e00f818b16f22eb4491825a81bb001400f818b0f2a0c6a002c0550662001200ac73f2275001602a834701be005433c80dd033a03640758005042a28e46ae421588fa1a3c39b8d7281d7129407540dd81be005402a819d01b2037417d84a301d5037606e8c7308a231a20cec189002903ae1aa801481bf0d2c02a401580aa0d2c02a83470029030e2df82f2802b015400a80c327ca0cc48b486550cb219cc06f8c891b5a1a3c02a8da11a72128413b81010b420d0c0ce8d9c81bf005402a80eb091e086c9f2867322d2554c06f82150d9a35ca10ac6cd00aa16841a191f71ad2358c65e84df0e82418c988906c81bf005402a93e50ce6195c48b83312aa6030c63a847918ce125438184bb0d16236c64d88d101be5e1c1798c8e802b0054612411f8fd2303a00acc3d002a047c3478479042a1cdc5fe411f80aa12645e4859b0f2a35bc1a185a1023d005661e8c0d042a036400a86752d8a092210ac33100a90676668817b0c3a137c3a0892b11f6211c28d945d0f31047e02a80dd08f20dec0618331023e19dc0ce8c1517ee2f4c1ff89b5042a234a0cec68b033a18443528925126245cc46e8995287a2f3208fc05501860374616811f27e6304a0cec19d18210b9600f8326847b4ecc11e42d7890a1d4200ec16d0039096e00f825a856f12241ed42998d225282121c2c305ed045630f9698814b554c05240158baa0052087c115021d0906343807484630364692419983820462002c37b0009037e06f82408317070447441638a1614c208fc47912ea2374b7f879518250376198805681af0fb48c2802280b7439c84a405580aa08c433a805b01ae037430f8af92ed60cf467640dd84620d4c06bc0d70462037424480550d46187c3e9898b10524f5468240dd80aa0e0a06bc05b0d1e19d402a823101ba035c0b1861f0d52249c4948871108a5adc3e988f915722f2c4e5833517b5035e02a805b01ba1a3c33a8231000633e4576946113962494493892b01b221c447d97991432035c67a8335104a328404b815481bb015402d811f02c6062c240861f01b9062e11880550c3e1f4c1a6833b17960adc5ed416383122faa08fc6750462000c67c861f0485035e8bb950f09de177407b8cf4812f187408f405b808a316c02ac231008a000c02a80d70fb2016c04b81630c661c1a0b7c69d00f1058e33a82e518e9025e0018231012e035c0b18b0b09121f6430f9223131605ba0b1c05500b6058c0c5863300061f64383418b808a000c63a868f0c3e0c4202dc0d7012e08c402280030286016c30586750316))) (q (ReplayFast.packedGroup 6 0x51b420c833881c71f4c415970e81af038c31a80d680e3000c03880e9002e0cf46ad800300e2005c8eb8c7101da13fc67b40ed802e0ccc074c00300e22c24073c00317d101c603885d501bf000c1d54071802e01c4244963927a903763e9860d0ec501c60018ed11b55005e00b8071293e349c026c04d0baa01c4a02811c809b0374038949f002e013463a40dd80e2527c00b8b0a81b3000c2d440718006005c0388231012e2bf2038c0d9000601c206cc017000616a40018b09009a31c204bc00303ad015600181d715b6591c5884017802e015404b409d8806193a04bc003002e01c62ea8fb50755015e147816280ab5014206404580063b32013c0030089005e7688003004e005c2d18d46802f005c01385a300060decacd860d079210641a78ce4808b0c246814027802e009c34291cd22d24ba499280e302ae05940118057008a35246338ced0c1a1f4c76487630ba634bc6598d3d034218d4a1040458946005c0138685264a055c8e680c522d21a440228c9f00aa316a022c017004e473406291690406011408382030946005c01391692f0a25b44b7897112e6230445688830fd608a40be933f1b2e3484253842f061e5c32022c69106f62cbc57c812708fe25b4911860d0089015e001802722d21a445968dc7193a351c1418d1e80ab50f430687d320e611fc4b683c90c9225043aa40458eaa25041e44027802e009c9fa8157008a319ca228d40808b005c01393f502ae128c02287ed192d01160228017004e4fd40ab86830912041c02b93d509120dec2ea87d90fea1f9c02a87d32b223f4202bc045020e005c01393f502ca4f6c3418489040a015cac99591017e0dec3ec85d50fce18343e98fd11c223f24a3a86b280af4fd40ab8055894618343e99447079219ec20c834119b9011600b802727ea055c56f9445164d009e00180170d2236fc5968dc7193a351c33d87850406129408385b928fe150c8e2896d12e25c1c459885d115a0d042ad812f06260a5c67240178d22005c01385ad0021009e8b485970006321458c8d371a160a0c6d44017802e007e00185a31b55005e1bd80111b4216746ce886109be20ac3ec8035223900460018daa800b18144ac895b22e622dca2c8822800700448eb800500060044199800500060464008832f002e01143458027003e31fc644849f064d007e00f8005023209d402240278022001400182d5065e122c351882f1cba397c4fb401f803e00140738002803f005c5e4800500060464008832f002e1a8c0229647105e576460c400586aa1a3400f8027000a005c02a8b8b0c560c4202ac0051615007e073801e804f015c00fc68d003e009c00286210c1601142a480e929822d9a013c01f000a005c02a8097004e03740ba86a3053e314419280710c75009e04b801700aa05d400f86790d1a1aa449280050ff6152401394c519ea0c9435189e0804f00140088303004e2bb204bc055003e1a34002801101d253044e38b67065e2e0202ac01100aa0cbc002801f0cf21a34354892522e601149f98097124e21c400b80112b6a11344e38388812f271c6a5401f800a005c00f86210c16011459a401f800a005c605801f013a005c00286750022025c5dd87c104f5025e00b80050cea2af40388bdd2e92300434686ab125623ec4938871124a004441280f702aa13bc19a8097179d02760028017166a1a3433a86ab124a45dc6038e1301ba2eea00fc011002e001434686750d5624948b98045036a56d41158bba800b187c346809d003e001419d8010800b1a3400f80050cea0644354801701be2cda00fc6750d1a1aa449388712d6e19d40c880d9002e19d434686a9125221ac4938871002203b45658c2502be174419a801e81b319d4008805501b211e41578411065a007a06cc055002e00441978c24813b19e414a86a8803f2f6400bc0dd013a007c0c58199002e45a463a8cfb0cea18840ac4017813a007c0cc8d5f18ea005c06c8d6c813b027400f868d01e10366346801f04f21a7400f818b0aa21a1441280f70e5614044348906813b187c33a801f03161a14102855101b21cac04e818902921a7433885b70d1a065a06cc01f0b2a062a04ec01f0316166406e809d02521a3400f818b0d0a0814351882f0cea322472f86ab0c421fec49290870736050a04ec17b01b2007c008819503361a340088b0d0c4202743d3419582f6007c0e082eb191105ee06c801f033200440bd81c10329066e2bb8da6832b1a8c418861f032a15dc0ce41958f822ca20bdc01f0d4620c40bd801f0b36062a0bdc1c10c3e06640088ad7094a19d43ed827d08a903660c4801e813b24a443596f703b5007e04e801f093203643538b74803f007c06c8011067a2e7a04ec0110666007e06c801f134e04645c5401f813a0c8c06c809d173e122400f868502320044351882916ea0cd4111959f16c502768b4801f813a04a400f80d90d46135206ed1d70021036606e80d881d708140bd40d981b21264075417b82da10ac99d82c313ed039e199801081b3004402a865301b2322206ec6750456011206cc32f00a9027604e800502322e2c18c80050d1a19d45cf847909320a4a04ecab500220154329804514322b7a02bc01106660152022c055000a1522008c0d900ae01143469565002202745fe4045813a03640ca80dd060a15240228b7c81bb) (q (ReplayFast.packedGroup 6 0xc1e9811b07220b7a148c21b04423f14148400f895622c4007823481eb03d407084ab01de0b8c0948143002e000c04b82df8c760f141d587b6855b12acb348374813b027445a428d87920a4a0f8c01103e20e9c2048097071d07c600883c9051a07c420a8097055d0a3600e83fb055a004404b822b08fa107c10a8fb505be1a5436583890e6e0df41a2828d2b02166419242ad86de005c0b6848d02864ceca6e81a52a4e0fd40fa863305590fae63295c88793108420d829f0792025c19c43c9884205aa1a5c83307910d0e1a1834b068e20cc2d083c98eae0f2484743e7a52a373a1f2ceeb1e06299c77d43dd940a4b2a03ac1c1041a5baa001c00300e90f6e00184f687a3000c95d43cf8006136a1e4c0031039063e001818e8757000cacd43a980065c1a1d3c0032d910e8600195b88737000cac5438f80062c421c4c00315f90e1e0018cea8707000c6a3437d80062caa1b6c0031b8d0d860018dbe86ab000c61d433980062c62193c00315110c960018b248647000c60b431f8006353a18dc0031b110c660018d7a8627000c6ca43118006370a187c00319190c260018bc485f3000c64942eb800631f2172c00318e10b7e0018ada859b000c6cd42bb800633da15bc0031ac90abe0018b88853f000c6ad429b800635c214ac00317250a4e0018bb0851f000c5d0428d80062bd2141c0031a0509f60018d1e84f7000c68a42798006342a13bc00316bd09d60018cb884af000c62442558006333a127c00319c9092e0018c20848f000c617424180063022115c003158d08a60018bd48447000c66d421580062b9a107c00319a907c60018ab283df000c59641eb80062fe20edc0031a89075e0018d36836b000c61c41b38006364a0d0c003193906760018db68337000c6d7419980062c7a0cbc0031a210656241820e83270ff42734191940a470a078c31f01e1058e0ae8c3282b305d4553900a826f3c2c0e18fea81c70b7422b8ede817702ec09b96e8803f000c6d5801f0b3a367200fcc89003e038c612816b1636058c6d080d3105614147b993472335048e07c951881c7000c0b58b1b1b56062c5cf80e3091e36b4282933f1a720b542cb8da10246056435d823d241105660018dab02d6062c5cf80031b4214146d584df0c4a0562091c0031d4e36aa071c00302d636ac0918b9f031630942d180e283171a0c8ce805481c7000c686816b163636ac33e879d01a221d448185971b42038caf241239a1a05ac58d808702463094a1a80d12d35048e00186250a0a36ac09185ad10f23682091c0030a0a36ac2cb80031b56218409141898f2220aa0bdc59723ed05ae00185a51b55058e00185971b55056642d93471ee505568008ffb0a1a40120a4c06d0a05015e77c9027051640ec1668057209a1ecc29d94f70291015e38f850b00ae3afc9cb4057851605547d0871f1d56142c37a8059005621344438a630122549412b80d505c2057c7b080571fb1055628586f500b200ac0aa84e10ab20564426888714c60244977952504ae04a40e08f6105c2057c00c8fd900864c020acc50b2659055638f8ebe80af010c28597e7001a1564806939700ae13c44704149a04e4154377823b09d63d8412a888706fe416437d874f0f421c8c82b80010eb61ee46f1413f8a164da4a9241278006093a091c7791b42038c6ce811d89be419208cc119036643a48788807229904663e4891f21d244e440690f281e3420c078908a81ef4c9c1fa40f190060002076c003108103a600187d90e75035e05e8600816b000c368407180aa0cbc02a8017028603a431886970d060aec35e81a3104e1404a068071253226f42658b9a80e3005c0a180e90c620aec0d180550d0645a434b86bd104e559c41a94210b3a503428087570e56139c8b380c5040a129c21782fd05f207f41f2807b00e2488c06b80b5027d03ae3e98cbc80e31d5c3ec807101ae03ac05ac7430e7a339a038c7570fb201c405a80eba2564454283913681d301541a48003032503760d181ef00da087c32b89a481af04d4146885701ee311a05ac73d15d101c61468ae480ab00742d1801d0d06005c0a186970c62471a00ec0030fb2566c41690a0802f005c8eb8071293e02d400b8055003a0b7a05ac071293e123400b82d50ca603ac02a407180e2165c00b8071016a4fd40b593db066a0cf406b868301ba0bccb0b877912be32f4074859d28161d5c05784cb053503a631a92dd03e21d5c14d40dd802e0cbc05ac0d7002e037405a80e918ea45a407640dd81ae01c406e80e924e203b463a940506c22cf2076c49719f61e4cbc240e981ae357a06ec0e901ae01c434180170036123c10f815701da03c42ea872b01ba091a078cc6d18d6126426f867b09e903b66ab8c691aaa137c33d84a509e903a62ce807081c736b468687691b41037634c84ad0d06081424782d5057614b423a801304fe048c2e0858109c5035e071801700e20cd419e83d301ae037464f8c4d18fe1a443e9873f0832509206ed78512de230442287eb1b2e331c39f84190fa6183440c40d7a7ea055c19a833d07a60cbc06b8c9f189a037462d40d7a7ea05940b5815727b60cd4217978512de21144b68909094a1f9c34987d30c1a511c2d7881128da157433d84190a12336406b8cdc81c71034768801700e2038ca028c890d2612943f380350c1a) (ReplayFast.packedGroup 6 0x3d9a061c62d0e7a41f454682dc80f32fc44498d3280eb0a2c471402183620082031c1f100ea00340228035051a030c41683ab0fb203a421f8445077206c481180630c82045403c406385161e442ea850509f61d34898914f00c64a9c38883e721b20aac85f4079905a0eaca28407586aa01e409281f1018600d4197834906820ab40c784cb29a61dac0ba81b3055e0c7c13a840b00e906ce0d982951efa09da0d9c15b0b763f6203cc03529a6475c0618079055e08c418f829f092a1b7a03cc48123ae00d414980110706056c03c412583e20494068827c824b09f409281f10252030c01a81b30f22063c0eb8003056e03f44d482630836132c7b041d783e200d4149955b10ea21744468595033906ce0d9859906d906ce1b0812583e204a42ac822d024a03f40da81eb006a156400181f1031e030c8eb94d303660a0c15d83870802149c7b084cb04f106ce10084832ac621bc0eb81b303b60b449f78d7283af0c543a282ad03ad07ae0f88125036a156409480fd045a2fb41e780c3048211fc8eb94d31bea07ac191849b06c64efa0dac0d301aa2fb2092c22d04a6534c1358101024a06d402281f0836b07c401a855900061a7c25582852c3e06d2142c4bf064506d60da81eb093e1fa42bd41b588020d8c0da848113760c1c43741b5893606d446f87e9248647d2135c22d03e21a7c458804484a708b4a6981f101860904069869f04a60cbc18f8d730462237c4b8885d0dcd094e061831f048200d42ac800303e2475c14f839b103508b601a8559000607c4061822d0482094c19994d304620c7c251834910360a7a129c0c3048200d42ac800303e20aecab1887510ba034c094888d0b3e0f6a116c0350ab2000c0f880c306aa1204a9d88731172534c18983ab04a507c6061819f824e07ba061c0d9072e0c140948403022e4c8424c803506aa0c4c36f829280f319f42064035aace00d4318801d00f200d4318809680f335bc01a863103dd00d60f885a303e2067c19c8285054a027c13594cd02ae00d4aed94050202532c248822d0b2e030c6b7869f0b12180c03c8723026202741b5867d08210dae5f983cd18510a96a66819f0d3e0a92135c2852996118ca66819f03ee525413543398b3a07c2142c1f11ade576c2d1956706b902766c08c11135e2c3a01ad5db033e07c4a0294cd02421c5c08d94cb08c608b42cb80c31ade559c01a81f7292a02ec18583ed013e0a1419c836b013a188c81f409da30202721b5ccc9162e34c460d826d1eea17147bb43398672332458b8d31183622a219cc6231fda268404ec5531a6500d6aed819f03e25014a66822d0b2e030c6b7956702ae0e7419c859d03fa0fec1b5830b00860a1401a8c01160635546ab80d309be0272142cd771aea0ed46078b0d01a602763118f80806b0d8c01a8285071a027469c436ba99a067c34f883a867353340cf869f007a0a9641d830a84d7027c18541f1aace00740f8819f299a0e740fb41f1a99a01ec1b88d6f2bb6046c18583ed013e559c1bd81f1012e0f6c1e883390712467c3a188d9113a0a94135826d06d60e3a061c19f07fa533408d830b0186534c1ee8b1c81d320b407441fba3ee139c02081fa882311f4adb8212881b3b048d3440382d60ce2131c10f06721e44022410f84c61e44182882f002212641e2827d08f6049c19b838305a21e144428313095e10a4087828d12ba3a7c32288d284c70f143c88262811b279404643ffa102415c0ea8f0487ab11749328b8087a7404c78181c31fc50f2600087e70cc1072e00185970525071e0e581c70386074480841c79dfe071c77743c58b4a0d0a122d49f048a000a0bbc5bf02ed0b8e1719426874f16940ce43918ef220bc1d4909686fb127c1e643458d2225fca03411d8fce1a44bd8817d02390bb63f4949a85c7245414c42ad87060ab419e80e685bf06946c642c380021f9c0a142ad87060cec0f742178906085c176429186760cf42658249831e07ba0d6c4892c161f641d5903482230cd41a7834d0222039c1c4411d8c724fca088c249035a0d341a0834f066a165c6a087790ed204449fa859d1a7a47dc08e4111822223cc6a0424986820cd4676421b9ef2074c7c642159e063dac0958faa835b0cd41a78d4882232bfc5fe80d119d903d63b78c9680df2fac4298c30801f11bc16183ac801b00341e9830503dd0036007800d1d420f4c0928382801f0f4c007834901cd003e255800d1d4223d4007803d00765ef2007c00d07a6003c037848902523a84255811b06061a7c11a84cb01ea3d5412740f5851625541ac960b0f623b9a037c00d2ace534c1e9818f2a020d3c220400f87a6025a006c3050286005c0d696af22f6003416f848902221a84529800f043500360d683050286005c2558489001a380c0778249046900361828143002e45a400191d7035a0f4c00683410ed65abc8bd806f071e0e24ae7821480df1224037814b001e0ab4124406f87a603d4bde400d89564d3c24484ab035a0a441828143002e0814999800d00de4c941ea865b05f90b7e0d683050286005c25584891c06246c991889704690a4611082910caa599a0d6c4ab269e0c140a18017034e06b48da83050286005c0d381ad120e000c1e982e32f7a0dd494282de839f415478181cf1fc50b7e31d81bd084e0b7a171c1ad060a050c00b81a7120e))))) (q (q (q (ReplayFast.packedGroup 6 0x427483d905d0e2a017c4cb843f09f20a2c1bd825d11da40e48f58fcb04a103069eb89c92b25027600184ab095e484c35d849108b2027401e804327ae024c074409d8956278c0604079809e12bc25584b108d211640318597045e167406180e300c6045c08080350d3e081c2c186b70ce2087c2f2809d0d761adc0808003000201e4500901720ba3fac0e193031e1501e610f85a3000601e4210811480f301e408f88931b821c046bb4115810e5052071c0c300c6013c2ce822f006a165c00181c7145e1f7a061c063009e16741178117015a001c25784ab0962165c01e804b0092030c38b80630b46180c01a8003032208641ad82e10c4e04fa061c063009e1164056804327ae012c01e859d022e040425784ab08d200d42cb869f040e160c35b86710bca027435d8003018628042c69385139d030e4cd8002815b013c23180e3015a030a071c0630d3e164c2ab85b2815b013c23480630d3e0c2c05686830b061492056c69f009e08bc18585bf0c0e12bc0319763024216742cb91f7006a045c05684ab01c503a656187f1162d038e35d8a050b2e168c8e1858d0181013e02788f5009e1a7c11c85928187046c2b7830a80eb06d417d80d11839013e10380630042118434f8235245a160c0d985a30b3a552401a8597009e01d4061882b1d0d030e031859d2a92165c0604075801a1214243817508ae1de407e80751eae03cc687407581fa4b245788f5a809f030c10380630042118434f8235245a160c0d9859d2a9200d42cb800300ea0034242848702ea013c02084c70379013e07e85a302ea1f64071874f0dfa2a340274075a9a6001c10380630042118434f8235245a160c0d985a30b3a552401a859700ea27ecb2980412452045203ac20700c60084230869f046a48b42c181b30b3a165c03a94a700c501d6bd3808100ea3c2a061c20700c60084230869f046a48b42c181b32a92534c01a95eb01d2049406141519b621da468941258b46132441540e98b3a165c36184e50b46195c34186b90bfa1c8c08a8485090e05d407184571fd5038e07e81750006038c4d180e9036a058a08ac003022a0302071c0e31fe23fe42898ff681e706d457840e381c63ff42838ff481c714340ed40c1964636c46ce84992bee30aa03ac075224e146489640758a1e03ca010c0630b464f0c0108471006a165c0018207245a160c0d980751056189c8434075840e018c0108471245a160c9e181b311ea165c2d2811b024a475c03a85a30b3a06bc0d8846b006a0304071815513f600fc0b984570fb205420b9c433075905560aa8a5b0fb257ac8ef917c82ab05540ba84332d19055600181bd0866115c0a8cfe11fbe20247f340e380062a3404081510866296c0ba80e282a306f40ba837f2d1903060318597040e0084238922d0b064f0c0d9859d01822a340c340c180c6165c103802108e24f0c9168583036623d403a859d006a000c0608041025f18b43c640e9954e488c0aa40c1a3ae04c41a080c10d8a139203ac0630b4616742d293c3035206c40108471006a165c10380b30eae01d4221844121d6475c3b5830b0b0606cc1ac825f01d21c1409840e98eae03a203ac0630b46169403a91d706b101d603193c3035e06a401084710b2e0b546f681b104b2018c2ce85a30eae169401a80b30006081c9168583036606f40258049026201d466c40218042018c02bc59d0e55008603185970d3e552491682350b3a046c09280570042018c1a4922d0d3e08d4aa494d323ae081c23a80350006160c0d9812f018619c42fb834101661d5c26581bd07320462097c3490d3e08d4a69820708ea195c35c85fd035608f4266815123fe28c41a08757026203a610c8cd88043018c2cb9549245a1a7c11a811b024a015c8eb820708ea008432c86b90366168c266814106b210cc0a8402180c6165caa4922d0d3e08d408d812500ae081c23a80210996030e031869f040e0f0a010c0630b2e5524916869f046a046c09280fd0b3a475c01a8003099a209c1ac81110d760084061812f036a03a46dc87851ed904be3bc80fd25922b2c57c867f05a2036c10d821681d31de40808087036a04bc42c887101d22fb431688531f1903a6074967703a63d82061cdc1018636c2092c6830dba564a010c4e52e4e1b1c010405780c648b434f8235040e168c2c181b303ae081c031869f046a48b42c181b30b46049447a859d2cce5524a6991d708ea00d42cb800302a20a2402b80b30eae06f41cc875880af5c9c12e80572c9e0eca02bc28b0006055c0b9839925a20d6c17083010ec204fc0f58057209d07ae0ea83e50b863c1a09fd06f1dfe40b4830813f207d076e2848ff2824b081c092847483af20ac0a041b38d6e17aa092c0630b4620ac092418fa07e135c7eb412580c648b447a869f2cce08d4a6991d70b2e00d410385d5024a00040a08997087e0a2c12e8393072a168c84e907b20723fac850871504761bcca6d87b9110e232c907875b09f2425c03287d123be412a0a0d2ff0d790496031859d0d3e08d4a698597006a081c0a885f10f8a000c3f98a050e4613942218393072a0b14092885b200617248a14125824a202480381d11e91049680581d11ea10276000949d0fd2027208ac11514021084207862d181e03a46bb41158202030c5978dc1010e18b40749415184503a606982dd0282) (ReplayFast.packedGroup 6 0x50c30d87e70bc10086010819d2f62032431e94d30be207246c24021833a169443797b102fa24440108299028500860ce869b21d600842c4814080430674a6985970b4a5ec425592e3004a0d24243832f25320082012c083004a5ab20a8c0c9174504760ce837b01bf0324041815502ea1f644f58fe681ab24fc8d540c9833a03540c380c90c6204746c280df086a0544b2781c882a35e4c3ac82bf0ead037e06a80de823b129c21793d504ce0694a93845b0fb207f41f78759028a4c6a064c0d501920dec06fc7d913d64282064c0d51ac6099c06440d581aa037c41380e38f22014a06fc0d51b0a037cab380e3023a0672071c3a70285037e06f819d0b2e36c206fc0d51b0a06746478db90fd2555c4b6887101be169459140df810630acab1819f1a2503560bf819d104e50146d880d5191e344c6dc8347065e2c8c99f8d3c81ab0b846dc8151010630ac06f8315067634f2041c0830b2e03541b6818f001a020ca2f819903520c3a06ac18f069e020c0c7945f07b6083c0cc809701c601c406a81ac81c7020c0c7945f0332083c14780850166025c1ed868522d20bcc77a80d5849a065a041c0830b4606246dc408381060b341568083059a0034187818906da066c071819907b6041c1a78349041e065c12680d508fe0b4417383171141038e04182cd0312038a0d4d33f055906260c4819c832353d428e8d84831306240c881a90f222c8c48787790356091431386bb20fd06ae3ec89eb212506260c493db03521e440d587d913d609a484941ab8352062400693db018a06ac09486830f22467419a800319b21d5c04e80b3010a3c020d5c1ab19164cfc69d41ab8c9a34f20c4c189032106a60a8890f031e00345918c8f033f4cfc1978d3c83231e442d2818f001a4f6c0c8832f0ef2054484b4191818a34f462f8b23059e323a0c7cd9d0107020c6dc81878b460672041c08302ff165c0ce408382fe30ac0c38db1096606741d3818b0006020c647818f1b0a12bc421838b245a358c24781010826344c06a885e831f4564469917323ae237c69e4187874e2c8a0bfc3a709322c8cafb8db082e7165c001416d881e1fa417a946d12b6190cb51416382da453c0b1915682db05b43fe8809228905b68a887ff2275058e401914282ab055c9fa8456827f2af40da8c04827b1194583405180a2276c56c412f838e000a092c40b1a9500960128be281071e44259819d105612cc09484972bee30ac0c58003084212f446c88470e72234c8b9917714fa1a54b0e933f0796543ca03947f0f021f8c6c28d3d020205f40bf87e10fca1dfc466960704ca02743ab80b301063d22089d3a52ee903ce265970e81bf03f43bc80f31ed50376469928881931c4c3f394128187093c20c829a815b03741a18063055a0d241b6878506920db4156834303de4cfc197834906da10bc061828b015a415c9289782815b0324061828b022602b417240c99f6a0322061c0c32ace037c7da80c38682044c13a80dd04520d0c0f780c304ad044e1a180d881bb0d0c41a848700e2005c0b69479233a044c21a814301c219641b88999004616440fa80dd00ce53741b991bd29510326ab380de80c7018c0f78097024a0c24191824101921bfc9ff824b020e0ab2092c1ef024a0bac04b877305c904960f780530f224cfc1568044824312144a3411f8d0648a410f965300ce08da08dc7d31ae5045e31881f6822b045414f847d0481045623c84810495039601a8142804f009c18f40c98fd20c8a024c129009101f61e38f9680a70324094807d0526014c07280e981b20a6a072c12906260dec02a877306a9014e029834f06d9014e064812901b20db4064807d0526014c1a4831305361fa424f836300a6093c13e847f049a03a41c182d101ca227c068820306aa043600681a081d30cf402940e5933e46ac45288c280a7093c18981290022124c04b829b00aa014c1aa40c981ca07bc03e829306da067c19f835100220e0c074955304fa03240d08313049e101400886950fd20f8ca0340e980220c4c1aa80e9002211f46b7831106a20e8459e40e985820682072c1ef01c70d4c1b6406380c6037a024c1b5009209ea03ec07d01c60684189801100c60c440c287ef068901f6071836d03420c4c074829b001a0d54100834904fa0cf41c180e5117e01f4031831081d30d4c06c40e3a9ea0c4a061c3eb05590306215812681731b1c4f740ad8832095a04ec73d291d017e34085511c29013e08781a0806f004402f8311009e068424b8036809f0db4087804e806f552c8bb803680bf018c0d08011083a0db402f804503de0cc41c8859b009d017e4f28382809f01140f7404980920c9406d822a809303540688246804b0b840798af101a2309a004c71925e5001e0318597009e1164056800900f2596c2d292d50182168c2ce95470d3e164c25784ab0962118c01a8007258e06ac5028191004a000c04e805f009208643138a1080bf063c0de84430516284402f81d10279027605989fb007e0a2c02f8457145e0eb202fcfe51fba3e4449b8fd6804b000c272812e800f018c2cb804f015a01e4b2d85a525aa168c2ce8007095e12ac2588035000608942ea85f10d7602740008025010e3ec484e907b1e161c5402f965309f23dcc47780b910aa04347d8909d1e160c3405982b3209500960128a011f62)) (q (ReplayFast.packedGroup 6 0x93c1568293010a013c00681a1020e036414d824d08fe57e409688492355013e149835501a2025a024c0a500f20d241a9804f01fa012419e834f016e132c06c81b507561f640478f7b08320aea05bc07906920124027835301fa036405b408f836a0a6c126808e816f06d41d58918814b01e41a7824e811f3d749ec93dd26ae3d7c7b482971dc101e61a48049009e06d4413834906a65ab2027c3530b4603641a7804f0006023c21783ab0fb201e482c408f8b46038a027c5a3055a0d3c0278107011e04cc042824e811f0ab4b548856809f168c086404d8d06013a024c5a3009a000c0478349069e0d4c13d8223064e0b4404284a30092003417c8203020e572406c887d11020adc451970d10ba22744568417049a11fc174836506ce04b413882a70542498437180cf018e09bc08a404984f6012412380978906037c0ad824d05ee0652026c08f06920d3c2d1809704f6088c15b82d1049a11fc0268049048e46ac10088a127de0c6c7da80d505f1013615b834f04460d2413d833d06a61224026960b0286029418d8281139902962448349069e582c111827b056e09349ea87b10fb21f4c2cf81a92171023e2d182ac809f005ca088142806f1da40a24031824e166c018804f096605c41b0808f067e00dc1b680a503cd023e2cd8361009e12cc0188127078a023c0768138811f013c1c1817103425ca446991732902169c1b6404f878a09f41e2859b009e0ea43bc836d021e049c0188361034205ac1a682ad011e0d540528003049e109c1b682d70f75023e0aa8770809f04a41a98190806300c40278052806305842cd8127078a04a40b881e509420b44071836d07521de40d3828b02d611ec0f6955d07c2234c46a88d7018a228c43596ab047600c41b0831303ce0334a3c8003030202dc084822706d220cc41c8627109e44fc0ee808f0c8107b60b0816b08120c4a0f3c74506a9079607181a7066e0e0a0d3c161025206441e2859b07520db40b884970626093c202955d11ca23620b8c3c504f905861e2834d055a0d4c1b6810f034209f41898817049d05560f288a0806f0cfc19b8036828b067c3cd413982d60e0c13e958106a904563c3890081db12bc360878f0caa08d48bf81a7027205c202ac48727a90046008859d008b07cc02a875701da01140f581d320f9011607681e70022011421a97b1085e0fec075819f189a1a54a128cc681db01546738011008a10d402a80ed0d2e1d5c21781a9022a263c502925b0236422a08ac045002203b432b84cb282103b60a2804500aa1d5c00881e72f6210bc0f981431c2e072407687e7227103b60e48027033e06a41c08cc48183067c59740b593da5042056c20b04120fb2031c06320e241f40d79062808b01540228757002207cc2cb935d014e015441540a7a10e41b40eb908e80c7018c0de81d720bd018e83781b120c101562d18010808b167400840278352067c62540118022029c013842f03de167c0224011804e10bc21583fb00c6015408a801129a602b412a822904ae125c97a96b704e902b6013842b085e018c02a81f303da02b414f824b01da096a056c027085610bc031805503520fec056824103a61f4c0aa40ad804e10ac00881ed29a607cc05682e502c2074c7ef40ad804e10ac151829a8023009c2178063028610ac02a801107f6045459e40638182009e01381ef00c610d40934063804e07bc03180a7067e0d2a031c0e302f1009e1078129086a02b49ab8063004e093c14882ad2b0626b2031c435015a04a4013824f03da0a44156958304da018cbde800d266202d43ec83ab250a041c7dc40638252018a013c217063202b421a802726ae4cba10bc4b303de083e04b843c811f141404740218a4600820f8c515004107ae3a0802083b7145c01041d78a260082044c0890041074e311802083a3186401041c98c2e00820e3c5110041070e2878020837b143401041b38a1600820d8c509004106be28380208357146401041a98e8600820cfc73d004106763cf86e883370b5416d41998a7e020202ec49905c5002602e8008809b0c0c02641978252062a0c8c16b1635054e2fb8152801f1184007418f883a104c2038cb4831311741ea8b5881231a0c914803d1271016602c8f050a1e145483a90670f664aca02ccf05051600842a2852f0a761d1c84083ff20ea419c02c85c3005a4264048884d111e483c95080010f7e259415a9044830f1bec274417fa2d2000a01bc293006e093a03ec17f00fa3e641de8fc080fb0efc03e417f87823eea0bcc357078a0d720b6c6250041050634b8140810f021c01040f581ea327a09fcfb5034104f609e813e82ab3b74b7a415183fe06f4001412f83ee04ba098c6271fbd0476010817920d9037e04b829a8193125c74e40c38fce2ca204ec1310041020e26f802080f3025c06140058836186c3f3869100090086010818e804b127c0b6402180f2067401297b10956081c01080c9010630ac5d194351a260d2419783411b72336404e8757074e108c82980b32a2628c410c407981be0672012c0c917460094010808318560f14a1a8d12804b323c5918021010630ac0648ba32d26112ca1a8d13065e34f41a48ee51b7100860108151023a21c46b18191191d00860ce886f02a25ec40be90eb0d36081c48885a500421ae439585830b1e162433880790b6e) (q (ReplayFast.packedGroup 6 0x248e140d98b1e162400340b1a036176c89940ad80121d5a055c7f50186000204acb271596036c57c4085809e168c2d3801c80e306040b695d280cb438c09690de80c3527c038405b81623c8a024c12900920072010c5c90041007606c801c80574b2409d400f801e4ec41b78427090a5b0c090400f83de16740078267009e0dbc242872b02aa016c3bc92c90056392409991d926fe0acc0f285ef0bda264a02dc1ef04ce0554197834104564dfc099400f86de109c242800f010a016a007c0610762109c242933b03de099c027836f094e003c0a88635000657aca0194dd25220ddc4c981cf0552570c19792c8801f109c242933b001e0dbc15e803f1bae0bc429c8f1b041202b40db80ab1d79016e0f7826700c20ec402d8065045500ae01581ee80c307bc133804f06de109c242806102aa0194042809500571de4964802a812b01940f7815506821aec04e9491259a01ac75e4085a3da5dd2015c6bb005501964b5813280c316740f7405b809e0b5c15a92d713e901660068adf03de527c00186270b462cbc9fa816927b6003434184851f3e2ca42ce9717033e1cac01c805906ea14041a080b30eae03b435d911704523d2202cc1ef0d061674ac887792c2e4b248ed90890eae00248e1874f0e4226ca01cc205090a129c1b7857505fa02f4ac9402d831e0432015c02b024a069c0de91068057443489a81b12245002602d8059058e1bf437d86f90e921d2c145805305920ad40048f33223a432c859802b272a221c447920f0eee447c01691090b12161c9718061223500b636186c7255e4aa411840098df21bf437d8009048e08f40428f191e7600e49ca8065005902161078248805b221c447920f012a4abc1188f53077217543fb40098df21bf437d85890b0e067401681f1213a162437c86fd0d860214004904a810b3f347d991e501e90026004808520710676774823b1e4103d604280612095021644891eb272a4282030c719001201847cd405b8e96016416386fd0df61bdc37c86e1051643fc85890df21f200e416482b51e5243240d990e30b12161c7e1808521f5016611b80f50d321bdc02c8e490e961bec36386bb0b2e16940ce93f527b6122402183410ad603ecb0b822d017a016c724872b059213140d6847512ce4f1418e817680b703d437b86fd058e1aec02c8e490e961cac37c824100b506762d285970d7603d434c80590df61bdc3a4874b0e6a0d0407e82c9022206b42c488b1042a2cbc3cd83f91295016e502805a81eb1d24415407d80a603f202cc7492a6208dc2cb82c700b20b240a840598e9201f43a582c701ea00f44158111066a1e140ce805881eb1d2441582370b2e1ae403e874b0e561cd41a08111098a0c8407a4241ab4615d207ac54301e908de3a4882880fb01f43a4836d0d761d2c16386fb0592090203ec749058e1bf437d86f90e960b2403e836d0d7608dc12583850489092e78b880d1e2108de12283851d6207c4814407d8e92014c15a836d0e960b1c37e86fb0df235cc41583410222055450286bb1ae612141d783b3165e0db42cb8237073e03f4b0b83d903ce527c07a91dd020e01f211bcdc1165e0db49ed81b501063e144038f80841f08dc107885a847b08f47a84247a19a06cc79040d581aa07c40e1905e848b41a478381f1210509068288ef903e2413202cc059210108f688e81b3226108ee7948f4f1ea23ccc78c80090072388a11ccf2321ba06cc8704237846e070c0f89108846f3cec0d78f328463019415c422fa74218f2116c6b90ae108ae35d8062845306cc8964227843203aa111c6310639022e158808a81db03b48858227220503b6111822703b603b2111c223035e06cc79e421b843608a40de81c71e7d08a679c81ab2245022e34b92cf01163a8a076c0ed1e69089e0de81c703623cb2111d105224207c479b421b9e8e44d40e19128842f3c2c836820f836641ea0f6cf4d225e06cc88c41e79b2e1db46c541e583ba3cfc79881d71e8d07760ee910d0356444a0eec1db03e244d20d6c1ad1e723cfc0d78f30835b06b488681c3220d06b60f881b32245069e092911280df01bc5f68769186505c60cf908e82d7057460641619dfe06f477e415b81023fca074cf0101d23bfa0aac427090a0dbcb92804f0eae470c15a89f4827f1ae405341399ece3d8c0eb8f6882673af497189f4824f195432b8126825b06cc7944127a47e17f2044c0891e0100c601881ee824b075c0d79128804b189c012411582ea4002087c2d5095a46844c140e38166038a086c189021a32fc2008cb6821b499409241099e92075c79940ed9e56075c79b40e983ae3bea071c757012d037e7a28f49037a3cea06acefd035e3bea067c0cf1f163e240d78f82819f033c7c081b11f0d033e0de81d71efd0336af58118816f000492c8807100a41f200bc0170285025e04b80b6818f3e940e38fa8816f3bec78081b11df901e629a8078814b018c0258920812f025c83181b320e1025e0e381db20bd023e7b281c71ed1021611d871900121d6c44888990f9a4d4203cc96b07e9014e2d28030809f0d4c02785a303dd013e2d1804986a603a41a4804904fa11fc1a7824f049a0ab41a9804f00f246ac4539161114245dc3c88053010a0d54bb786432ba204fa042c34f049e0d2413e824d06f606b203cc0c501a247341aa404f84fa) (ReplayFast.packedGroup 6 0x3ea20b7c0a1013602a4052c0e700c50286164809b8142065c073806900da026c00e816f00c502860738011033a00f40fc80a1014a17ec05b81a58e4a06860428008814b02843af80110142039c052419d80a600e40574197833a014c0cb8011209d06761dd8053032e41c440783bb01ce014c0cb8041224214f4945880b2249065e020806d0a5602ba0b7c6030e4605ba0c7d5af2b4d062e077800901b60982017c02f076d062600480db0af106162fd81188307014c1af40cd8e5e0332018c22d0061045e08b80308117022c018413f827e00c205ac0b5006105fe457803082f7062c0184091812200c20bbc65d006105060a0803080bf017c018411f823e00c20b9d411006105a60bd803082cb065c018416190c200c20aac37d0061006e00d8030829b216c018413b8f5e00c2099ce87006104b66da803082534fd40184125af8600c2087d3d7006103ee9ed803081ef48a401840ef8d2e00c2076c6b10061039e318803081c718bc01840e18d3200c206bc635006103564138030818b16b401840bf8d7a00c205ec6b90061027635b803080f71ad4018406b8d0600c2030c6810061015e2cb8030809b015c01840338062198c239866d0cd2196c03d402d80621a0c247821f006200b4035848f05aa00cc256871b0ec900ce016832d00d6123c0198205256e1b3c9e291d8805b00c4196890f00c20cbc222801b009a01ac92a803308de11a4bfa83f3005a38c203dc6bd0b3a08b2035c031121e01844a9806a809b00c42478683043e00c4487806112a600c43b28031065a00cc197890f00c2123c102800b00265ac42df814d029601ec95b84ad2f5e0f7c026862f066620ac04e81ca80f700c434b87310e66181a026d2b70e56043a01cc59d006100ce018890f00c205fc018890f00c20134197843f007201ec00d80bd0e1600cc04e40bd86660cbc415409da932275c0ea81cd1de501cea168030807300c4487806122d2000c03d804d065e006c039843f0072027407b8ef8813b00c40dc8143087e01cc35d893d203100e6018890f00c20134197843f00e6123c341822101de45a4001821f0d7618bc3ec89530072488c87f407b8062243c030848f0d060cb44a7821e805b00b40c4406b8062123ca16404d8062123c341804d043d016e2a6809c809f2144018404d865a00c402680ef22cd0136018890f00c2493c018832f121e01842228205095a123c1f7846f021d00263ab80090e9d012606a8eff20de06cc83040438fc20de2018c0310092039a01cc129010e46a2013c07b025201ac9ed93f5018a055c0268173017a00e40a181d1004e060c0ec886d10ba04d2013c0bd00d601340b981290072050c0e893f527b6013c03d8489001a009c1a080432e1610b4096812900b602fc92a85972c2d016e35d805a817f18f477840438252050c0e881b9008602fc0c28c7e817f3bcc35d8ef080870d04094812c804f05cc094814303a201ec006812901661d5c013863d1e7900e605e806b009a013c03d8129001a03b409280b30eae035c09480b302e64fd49ed80430d0601ec6e98eef030200e48b480e1017e15fc8fb80e2817f1a5c4348023276614040714039825202cc03d8dd327ea4f6c0218683040a04cc3bc80fb1e0602fc01c81e6826702cc3ab81331ba615ac2b985e901d104ce2b980e2824b0d0403580bd009a4f6c0948125025b165cb89412580d603b405e804d02e61a0c03d8697024a1af4265816d00b63bc2092c6bb1e1503b603580bd009a05cc9fa93db00861a0c03d8129040a27ec0768341024a0d0434b804f0d7a132c2b5822d0bea054c9a3816d013a08e47a1837f10023d02092c12927ea4f6c34b80430d0608142f3924f08660494234866d045a518a092c2050ad617aa076c129017a01ac9fa89fb27b60134341804f00f6122410287571ba63c04076858502c103b634182050bde17ac071856d07d1035e0138f00817b1674035404d80d64fd49ed8043025212241028061009a527c00b81650ad6167434b84cb098a18c4116801d268e19ac05e8999004607f40368a8d045501ee035807b02524fd407b8173009a1aec07681250986078c00b8683009a1ad435d93f502ca527c03093db091208142cb859d2b261cac06b412581ee05cc094807b002e013435d80ed0d6a4f6c9fa804300c215aca4f8489040a07f44cc80bd0b3a08b4262866a81ef167404340398d2e4f6c9fa80430d060814338803902ed03b600b842f257901ae02780e6803b03dc035801d0446027c21881a50b4603b43958133025a1ae4092908e826700740d286310b2e01ac21881fb00c504b62bf85f92a2e5eaa07bc01d00a601ac111809f0862069407b4125825a0074092806b034a18c42cb843103f6203c826412d803a04940d286310b2e01ac21881fb20c1049600e8597033e04940418dc0824b168c00e406b803a18c402981a5024a10acaeb81fd0b465244035927d1d7a05e2092c01d0c62165c02981a5024a07f4a93979729221a0c0c5806109125d6a092c01d0c62165c02981a5085e00440fb91f70b4603b404e85870b120d7c0bc82d5095a0cac1ef882b0169007600e805303de013c1b682ad006a4cfc0d0401d80a6007208dc0eb03d6046a076c75708620024076410da28644c40d7911c821306ac0f8911681eb04247a240ed81b60bbc3a740db8eae)))) (q (q (ReplayFast.packedGroup 6 0x2aa02dc011005601b406b808500970024392821680570044097801101ae00ac10396af00964cca015c01101ae019c036802b01121f640298077268e4e94047845f01d207d405b805b0097015c025408f8022035c033806d005602243ec805300ee4d1c9d2805100c213349ea846701d207d49f880b700b50226242811280b73c2c02d9793011e031c095922280ef004402b809880db5f840084067886a00443ec80850872014c26580d7013e019c08d90a080cf1f643ab806701d6022491140678eae453a00bc06100a6005a028c06100a20cec00b405180ae014202dd08b20ee071c785405186760cbc07e80112fc202547b9401180720042015c45b2cfd00460158057002100ae02d8061010a4c2c056816f26c1004605a808500a601840a1802b002e0044028806700da1de40da8dc1039258f2036c05b00a60cbc1a0964b095604b2033c08500b6014c2c4806700c2005c015806d06824d7c031406d836a37043f380a480a3016c02980110b12018400b80b926ba033a008c0b500b6014c0308017017202140a1802b0022030403183f700da2a944b581490fa202bc0288076815f4ccc02d801100a6018404280af292207e443384a726260fc4195845b06020d62028d3330682044402881071f7903069ae805a816b016c2c38a8d016902e607e8341024502d69ae80628057015c05a806100b6014c5948085165e1fd4061802b0c1a0d0454691390e7e2baa05ac06100b6014c5948085165e005c0088057001e183405a834115d61cfc54690e508322c2a05ac77901fa4b2404a8f8c814b067c060407783923d9a02dc03901c20184052805b12d602d405f858909964ccc0ff81fd02964b8c03b9761037e1b3c36189f50fae046205ac061014a02f405a81fd019a5d8205ac0a500c210d470b87d902c5016e0308057014a016c05a80bd09a613940b481ff085e1fdc0b140b580ae029402d80e100c202fc26581ff09d24d9c05c40a580c2014c16180850072036a045c52f0349018604280e700c200e40c58189001217d40b7406180720184045809b09de0292045c0570a7a4d72008c439002101860308435087202d49b1842f01ce132c0b986570116089c030843501e502d6030815d022e50242948061087210d4075815d022e0184217843901ce016c96784350432132c26093e102ee02d4a38824282bb0184073805b086a17ec3ec84cb02c501860b5815d00c2057c0b9415d81ce07fc0fe81a302d6059c105804d00725c9c0ae804482d7039c0fe81ff00ae1f6401c91f7030a016a0afc05701ce07fc0fe81a302ce082c026803902bb5c9c02d80bd0b09054e0c48142808f01ac102805301d2011c0398537043a1fe4b02411f823e00f44fd97a525a9025604a8153036a03446194153812a06d468b402d874600b20a0c44f158104fe0298142817302e408c41259cc203a207bc053059202ca025c6eb0b060492023c047009603da09cc8ab2e15049e0af816a81df03bc0a080bf2c76129c09384cc81db057456540c5afc23c2a02fc05f1e06031410d97e12292071c89740e9813a03b48fb804b0ae615a49d585710d8e03a40a780e70b810316062805f035a5f840f640c5810204bc02f80c500920022097c0570331049604e80ed0ce2489436384e481d3012c0a789392e7d017e02f81a51e06076c844405f80ae017c0748ecb1d521bec1d240e980be39242bf80e909a61bc40928081226a03d4386914681d3021402f80692225017e0748f3100be3d2c085c05709a503d602b92e323ee04ba02fc05f10123cfa02fc1090bde017c8fb83d301e1017e08485e31bd2392402f40e981d2042c07a8108821b03842bf857081eb03d42f7805723ee0f4a085c0e901ea015c8fb88bc8213015c37840f5835603d49d290b5053a4e9485a93471f1a162402b81691f8e134c7ff87cf050e44f207ac05701e3000c07386f081d31cd40ee97e1223102de04e80ed250615fc9128570813315049ae407ba23e44cc0d98f5280d31c94004404f8e420022022c0f5021244ec0ed9110806341ec01881b1038e3cca018cf490366445a011d7e1010a02dc01180032a5605b4027803120fa076c77f4031808a02142bf807b2a5601a4018929100da17cc07840699c6a39040eb8e44808b54ac0314023aa56018c011952b00d1008ea95808509de011401180990fa2140a06ac4dd241502de3e8800880d301a405b40c1839244e205bc0b701d101a6bf080d501d1011602987790eae0114bf094f700b6162417f875701d204e40cb80b702560302022c0530eae5f84034810d016601140858153023101a608697e106521d5c03180b3008a01ec277857f004600c4103846d08ce520c034410d8166011419487572fc207e4a48806d00c503560d581db009d02de83e81f120c5019606a91c280932a3402b80e100ca02f405b804880cb1ecca9786c300ae2a34272813f2bd60194400810c82df1ecc0b7875680d301a443380ae82df05bc164804882df1ecc3618757058e0b240ff805709d10546b8584a722e102de9948187016d04fe3918000816f02fc0a882c7262102a686890cf1002430a04fc4390089026e011809b0152027c050c05709cd008e050809b004605ba019c0b72d9e1d62011c2c501ce00cc0548099013e04fc2bf80ef10d2008c10585f9016d065e7d18fa703ae) (q (ReplayFast.packedGroup 6 0x3e7ca36804316510016029801b00ae00440018045000a00543e487d9004a0172002c05300362b2c02b80110006011400480e300622ca4007922300aa120400240158036015c0088003008a0054029801b0022488c08a401580a6006c02b80110006003c58a840f20a2006c265808501c2014c02b801b0022000c59780190276012c0078b15081e013431390ed086601b400a8aea809b03840298085009a015c00d801902760044025800f162a1fa4001840f090a451488081630c3610cc04580ef16510136070805300ae006c00c813b0022012c0078b150fd2000cb27862722890066029805700360024018800f094e038c594804d00221f6491187e71db6455c02580fb0912518c02083d705fa0062025c0530036488c3ec801102b100c600480e3006100260428053165e0024594819f00b6015c00d80110006074459395f101063e7c0258b15001e0224553817502b5012e00d800d011d002602597e100a6012c00d801100ae004c2f785f1001204a4244805902960102004c08500a62cbc0cf801b00ae0044001805f00121d7c040872700fe2c5420787e922020b2c03d405f80a6006c02b915101121fa402ec00f1629012e0708053010a006c02b801100062cbc02580bf02da195c0c5819f2275012e029808500ae008c2ea801b0022000c5938b2f02da020c02592c9033e01748858065001201a43af837f221e1c9c881828b0fd20b1c51b80a880bb006c02b816101021c14044404b80a6015c593808300360044001816d00be4d74886401b80360642022c05301d900be041816d0299001e003803900b500b6042882b0265006e00d8053005e03940708499005e0004a13802d00ba05f4119839d002d00b6017897511ba1264022847d044a00b425b402f80a612cc0bd8acb00a62b7c0428053005e2cbc02b8b27011a1d1420f8af9065a2baa017c053008a11f410084b30096015c59380cb0976234c46a887112f6019c029808522e645dc597823f005d019e04280530966012c022847d165e12ec46c884711a645cc568878511be5894410879915aa050c3f082df033d011602984b302f62b2a016c053081210545698fb51601006e029801b15be00b402982d8805b015c001802d00ce014c2108aeb008a1b2c3ec4067810a014c016805700061084259882b15d6011436589f8808b02140298b2f13ca0112016c05700060244145957311a6014c259842100ce09cc029806b00ae066c25684b32c025b54080827f00e6159c01640918036015c00180531596032456f401b803602440708053095e08d4a69817d00ba2ca2048c0570006475c0428053165e126474e8abf02aa2aea00dc05301222be400d817f010a014c5978aff02aa2c52048c08500a62cbc02b8b270006108424c955d11b2211c01c8036800f014c0428006811f014c56f408980a6004455380530022488c3ec8175200900bea40802e80ff10b40a8406d810a58ea032c06d00c9005e00b81f680f302146734077810a2f5a03ac0111b4101ce042818280db02140564067810a05e2031c01102c9013e029801102f5012e252805309322b5a022c05315fd010603993c9021d00f6029807502822c9a01dc37b024e1f6400881751e5d00c602980aa805b01ac016400781c6001a010c421097a236446b88fb10d621143138087033e077c0108818805701fc1184013808200ac0e08a2f0382004c0298031005600ec01e8979023900ee01d90168027014c0159017002601040e080b3059600ea020c02b002e072a009c02b002603da01dd05d038a3faa018c02b00820282015c02b000200ec04280310096423a018c02b013a0004304872b0e6a01140188df1045d01160ed814c807704940e58137202d00ae0158045009e44ec01d8f45038e03d4893404f8056013c03180df0356070c896406381ea0112027c02b008a00ee0858162805700ac0428053009e018c0a1803b01b64512031c0850311013e015808500a6405c2ec81528057021402981a50312050c06d802a808f00440e5403b8bba175c80f400b801600ec04840078002047c003800d1055001e023872b00d608149d08007009e00c2030c0f700c6016e000863c80ab015400881751716049c02d97e11fd5016e0088b8b024e05d40984055804e014c585405181b24cca009c1e1002d000600880851056035c000805b0382015402d80d7042d000600080d701ce25aca7680b68003035c000808500d2015c040805b2fc2085a000c0d700b60144030806701ce5f8404e8085021a004c000806d02e21e2a036c0d701ce014404e805b00c2019c08680130b0e16244b58011010a46e41fa843102f1019e6e88e4503b638d2030c0d701ce0422028d7e100b6035c0288f0a80b707a400b40138be6004ca3a405580ae3c2c0cc80f100a3423c0e3907a802f0044042882b0072015c00b402b8162449a00bca8d002e00ac04c811c8057064c0534017802e2a340a483f700564d74053402b8d861b3c0f98a1a802f039c04d817309de1992008c02b00da004406b8017151a0474033806d0022005c0f4805101ae01844b585870b1201e40c688f0802f016c033801101ae0184015809712d65a94036805300a2021400b835900aa54cc1e440178022035c015805b012e161c036805700c216244b5806700a6005c1a0811101fa271405b81390126) (ReplayFast.packedGroup 5 0xe46554005801200140268039010e05b40e0802101ee002a002c011000e004c01880390009004e0088c25000f001c016400b80163c2a008c039002207040b680872fb6008407b8f0a802352bc00d40098072005402781cb00220054027822502da021c01081a500ae00242ea801300164ca403040138026014c785400bafc23bfa004c01102da00840d0872700ae1d7c1458087002a005c00c8009001500660438a370056060424e807100c60b4a00bc1a520f6069400c4009809e03ec0048ef6802b00e400f8011002e05b4043802700421d7c02b801505923c2a00ac16d002a0d040374021833e0082013c16d033e009c010c021211d009e02b8081000a00bc60e4021833e5f8483e401f8022072c01c800183a6067c000907d034a01240d04011802e007c042804f004204fc008804100c63e52008c011004204fc02780432f0a591c768897500b2011446e86cb233e01da010c02700420162013c04f0022010c24b84090d2a0bb2010c0390039007e00b8031004e00e4005c087003e002cbed8012803f5f6c7854017803e00e402b820d00fa005c0088003010e008402f80650d2a008c041819f19d20cd4048402180e63dca00bc20d00fa005c010803d1ee5005e1068021007a01cc00080750cfe00a401b896d12e621c444182112a1e055c00b4037af0a555c09f87e9003a33f2014c48300d621bc43a9173108e5e14aab8037027e1fa400e805480431294101847d01ba4a24010917722e608fc46a88d90046345c1e5950f28fe555c438885d108e0194046806900ce051c3c087830fc601740a280290e59005e0be8016803f00e402b808f00f2089400f40918ebe32ac78040798022000c043809106821d7c780819f035201e2048c011068232aa039c003010e05b4bf08f671dfe01cc515408f89665f6c06e91772a1e05f401c80128043126403d400580420012029c05301a9009e0138004810b02145d9408d832a0012045c0532f49021e04380048113014c09e406f810a01ba041c9dd000901fe02989fa80f757dc002407380a603e2036c08512bd01aea9d800480d3040c0024067820a0012032c0d10009018e083800480bf034c002405d826a001202dc0850ef101660428d9680ab02146be404d810a327a025c085190d01160428d72808702146114041810a2fea018c085187900960428bc6804702146e0401b810a36b2005c00500a6018c005920a80335f84837401580465f8483f400f81c2021402d882b017d002602980b306825c4a002c05700360044001862700a6038400d800900ae00440018005001a04a424480590082015456f92230296053c20d84a50d2a))) (q (ReplayFast.packedGroup 3 0x13c005807b08fa084c02b8039001200740cf8c7b0812204a005c009004a11f42e388d510e201ac02b80228007002c00280090932588c25d847d001a000c5a091691661003600484990976013c4ab400b893259444694007808e001601c8087000a031401c808702da3bfc002c039038232ac164816d004200240268007000a003401d8004800f015c0029333001a02ec00380110016001499981c1011600fcb57807f024201447014011800e001400684ab2cd25abc0e080a301fe00442428433057a0b24b09933b076606ecaf580e30065004600380052666003405d800b86820014006805b00da02247b540078382) (q (ReplayFast.packedGroup 2 0xc027805700721fa43f3813f003a31dc5de849900f631ea001c005039500060018039000a001c004804b00022d1a001c00503960024001804f001a12640058785177201ec02b8c60801b1264004804f001a467cad3818f08fa0cb45da400d8012013c5e488d322e6513c09f88230c86235c42288d510e2) (ReplayFast.packedGroup 1 0x5000200d40014005800e001405e8039001d001600287f52dde04fa002c0031f6a000600480070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35842 : (runProg 6 (evenMask 217) (s35842,get4 s35842 0) p35842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h60 h62 h63 h64 h80 h88 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s35842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z3056 60),Z7275,(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4260,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1416,Z5116,Z1416,Z1416⟩,⟨Z2238,Z6092,Z2238,Z2238⟩⟩,⟨⟨Z148,Z3464,(R (R Z7470 u16 16) u80 80),Z148⟩,⟨Z983,(R (R Z4583 u62 62) u126 126),Z983,Z983⟩,⟨(R u29 Z1506 29),Z5259,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),Z6416,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z300,Z3674,(R Z7732 u64 64),Z300⟩,⟨Z1146,Z4826,Z1146,Z1146⟩,⟨(R u103 Z1809 103),Z5448,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2554 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z518,Z4013,Z518,Z518⟩,⟨Z1318,Z4980,Z1318,Z1318⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5663,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u63 Z2789 63),Z6994,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7391 u64 64),(R u65 Z32 65)⟩,⟨(R Z721 u80 80),Z4346,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u60 Z1432 60),Z5143,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u42 Z2255 42),Z6256,(R u42 Z2255 42),(R u42 Z2255 42)⟩⟩,⟨⟨Z182,Z3527,(R (R (R Z7487 u16 16) u64 64) u80 80),Z182⟩,⟨(R Z1010 u24 24),(R (R Z4714 u62 62) u126 126),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u29 Z1567 29),Z5314,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6532 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3741,Z7776,(R u103 Z344 103)⟩,⟨(R u88 Z1182 88),Z4864,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R Z1843 u40 40),(R (R Z5504 u62 62) u126 126),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2602 113),(R Z6817 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z546,Z4084,Z546,Z546⟩,⟨Z1347,Z5016,Z1347,Z1347⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R Z5723 u62 62) u126 126),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u104 Z2872 104),(R (R Z7071 u16 16) u80 80),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3325,(R (R Z7417 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4426,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1463 u124 124),Z5194,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6322 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3575,(R Z7566 u64 64),(R u65 Z232 65)⟩,⟨Z1029,Z4757,Z1029,Z1029⟩,⟨(R u88 Z1637 88),Z5357,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2505 49),Z6636,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3813,Z7830,(R u104 Z392 104)⟩,⟨(R u88 Z1238 88),Z4922,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1859,(R (R Z5557 u62 62) u126 126),Z1859,Z1859⟩,⟨Z2647,Z6866,Z2647,Z2647⟩⟩,⟨⟨Z565,Z4150,Z565,Z565⟩,⟨Z1370,Z5064,Z1370,Z1370⟩,⟨(R Z2133 u106 106),(R (R Z5812 u62 62) u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2928 113),Z7126,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3399,(R (R Z7446 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z930,(R (R Z4508 u62 62) u126 126),Z930,Z930⟩,⟨(R u93 Z1488 93),Z5226,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z6350,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z281,Z3632,Z7698,Z281⟩,⟨Z1095,Z4787,Z1095,Z1095⟩,⟨Z1735,(R (R Z5406 u62 62) u126 126),Z1735,Z1735⟩,⟨Z2522,(R (R Z6716 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u42 Z478 42),Z3864,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1254,Z4948,Z1254,Z1254⟩,⟨(R Z1946 u40 40),Z5612,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2734,(R (R Z6935 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z593,Z4196,Z593,Z593⟩,⟨Z1396,Z5091,Z1396,Z1396⟩,⟨Z2212,Z5996,Z2212,Z2212⟩,⟨Z2999,(R (R Z7196 u16 16) u80 80),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u60 Z3066 60),(R Z7286 u64 64),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4274,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1420 60),Z5122,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2242,Z6120,Z2242,Z2242⟩⟩,⟨⟨Z160,Z3489,(R (R Z7474 u16 16) u80 80),Z160⟩,⟨Z988,Z4601,Z988,Z988⟩,⟨(R u93 Z1529 93),(R (R Z5266 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2382,Z6432,Z2382,Z2382⟩⟩,⟨⟨Z317,Z3708,(R Z7740 u64 64),Z317⟩,⟨Z1164,Z4833,Z1164,Z1164⟩,⟨Z1821,Z5458,Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z531,(R (R Z4042 u62 62) u126 126),Z531,Z531⟩,⟨Z1327,Z4986,Z1327,Z1327⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5675,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u63 Z2805 63),Z7003,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7401 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z746 u16 16),(R (R Z4363 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1441,Z5153,Z1441,Z1441⟩,⟨(R u60 Z2259 60),(R (R Z6296 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z187,Z3534,(R Z7500 u64 64),Z187⟩,⟨(R u88 Z1016 88),Z4736,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u93 Z1581 93),(R (R Z5325 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6552,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z353,Z3760,Z7782,Z353⟩,⟨Z1193,(R (R Z4892 u62 62) u126 126),Z1193,Z1193⟩,⟨Z1847,Z5521,Z1847,Z1847⟩,⟨(R u113 Z2612 113),(R Z6838 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z551,(R (R Z4114 u62 62) u126 126),Z551,Z551⟩,⟨Z1352,(R (R Z5027 u62 62) u126 126),Z1352,Z1352⟩,⟨(R u104 Z2067 104),Z5743,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u104 Z2880 104),(R (R Z7076 u16 16) u80 80),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3337,(R (R Z7421 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4456,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1469 29),Z5203,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2301 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z255,Z3591,(R Z7587 u64 64),Z255⟩,⟨(R u88 Z1034 88),Z4764,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u88 Z1647 88),Z5363,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2509 113),(R Z6652 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3825,(R Z7836 u64 64),(R u1 Z420 1)⟩,⟨(R u88 Z1242 88),Z4928,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u104 Z1863 104),(R (R Z5582 u62 62) u126 126),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2667,(R Z6873 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z573,Z4155,Z573,Z573⟩,⟨Z1381,(R (R Z5071 u62 62) u126 126),Z1381,Z1381⟩,⟨(R u42 Z2156 42),Z5956,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2946,Z7155,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3427,(R (R Z7450 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z934,Z4535,Z934,Z934⟩,⟨(R u93 Z1492 93),Z5236,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),Z6366,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z285,Z3641,Z7715,Z285⟩,⟨(R Z1117 u24 24),Z4795,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1761,Z5422,Z1761,Z1761⟩,⟨(R u49 Z2526 49),(R Z6747 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z491,Z3880,Z491,Z491⟩,⟨(R u29 Z1266 29),Z4954,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u104 Z1951 104),(R (R Z5623 u62 62) u126 126),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2750,(R (R Z6940 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z600,Z4210,Z600,Z600⟩,⟨Z1403,Z5097,Z1403,Z1403⟩,⟨Z2220,Z6012,Z2220,Z2220⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7200 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u60 Z3073 60) u64 64),(R (R Z7300 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z693 u16 16),Z4292,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1424,Z5128,Z1424,Z1424⟩,⟨Z2247,Z6160,Z2247,Z2247⟩⟩,⟨⟨Z165,Z3500,(R (R Z7479 u16 16) u80 80),Z165⟩,⟨Z993,(R (R Z4616 u62 62) u126 126),Z993,Z993⟩,⟨Z1553,Z5279,Z1553,Z1553⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6496,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R u103 Z330 103),Z3716,(R Z7753 u64 64),(R u103 Z330 103)⟩,⟨(R Z1170 u24 24),Z4844,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1828,Z5468,Z1828,Z1828⟩,⟨(R u49 Z2578 49),Z6799,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z536,Z4051,Z536,Z536⟩,⟨Z1335,Z4996,Z1335,Z1335⟩,⟨(R u103 Z2022 103),(R (R Z5696 u62 62) u126 126),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2840,(R (R Z7038 u16 16) u80 80),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3315 u124 124) u127 127),(R (R Z7406 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z771 u80 80),Z4374,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1447,Z5161,Z1447,Z1447⟩,⟨Z2275,(R (R Z6308 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨Z191,Z3555,(R Z7521 u64 64),Z191⟩,⟨(R u88 Z1020 88),Z4742,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u93 Z1593 93),Z5336,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u104 Z2466 104),(R Z6568 u64 64),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3764,(R Z7795 u64 64),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u88 Z1230 88),Z4904,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u104 Z1851 104),Z5532,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2616 113),Z6843,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z557,Z4123,Z557,Z557⟩,⟨Z1356,(R (R Z5049 u62 62) u126 126),Z1356,Z1356⟩,⟨(R u104 Z2075 104),(R (R Z5759 u62 62) u126 126),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u88 Z2884 88),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩⟩,⟨⟨⟨Z88,Z3357,(R (R Z7437 u16 16) u80 80),Z88⟩,⟨Z904,Z4472,Z904,Z904⟩,⟨(R u29 Z1474 29),Z5209,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z261,Z3613,Z7616,Z261⟩,⟨(R u29 Z1044 29),Z4770,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5371 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),Z6680,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3830,(R Z7842 u64 64),(R u65 Z446 65)⟩,⟨(R u88 Z1246 88),(R (R Z4935 u62 62) u126 126),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5594,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2676 u124 124),(R Z6882 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z580,Z4174,Z580,Z580⟩,⟨Z1385,Z5076,Z1385,Z1385⟩,⟨(R u42 Z2160 42),(R (R Z5970 u16 16) u80 80),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u60 Z2961 60),Z7170,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3452,(R (R Z7455 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z943,(R (R Z4548 u62 62) u126 126),Z943,Z943⟩,⟨(R u93 Z1497 93),Z5242,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),Z6384,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z291,Z3647,Z7720,Z291⟩,⟨(R u88 Z1122 88),Z4803,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1786 u39 39),Z5433,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2530 49),Z6772,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z502,Z3884,Z502,Z502⟩,⟨(R u93 Z1286 93),Z4961,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 Z1962 104),(R (R Z5645 u62 62) u126 126),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2779,(R (R Z6944 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z607,Z4231,Z607,Z607⟩,⟨Z1408,Z5104,Z1408,Z1408⟩,⟨Z2225,(R Z6026 u64 64),Z2225,Z2225⟩,⟨(R (R Z3046 u124 124) u127 127),Z7248,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u60 Z3078 60) u64 64),(R Z7352 u64 64),(R u65 Z28 65)⟩,⟨Z714,Z4314,Z714,Z714⟩,⟨(R u60 Z1428 60),(R (R Z5136 u62 62) u126 126),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2251,Z6208,Z2251,Z2251⟩⟩,⟨⟨Z175,Z3506,(R (R Z7483 u16 16) u80 80),Z175⟩,⟨Z1003,(R (R Z4688 u62 62) u126 126),Z1003,Z1003⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5299,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6516,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z340,Z3735,(R Z7762 u64 64),Z340⟩,⟨(R u88 Z1175 88),Z4854,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1838,Z5495,Z1838,Z1838⟩,⟨(R u49 Z2588 49),(R Z6805 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z542,Z4068,Z542,Z542⟩,⟨Z1343,Z5006,Z1343,Z1343⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5708,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),Z7066,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3319,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨Z776,Z4408,Z776,Z776⟩,⟨Z1456,Z5183,Z1456,Z1456⟩,⟨(R Z2290 u106 106),(R (R Z6313 u16 16) u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨(R u1 Z195 1),Z3566,Z7554,(R u1 Z195 1)⟩,⟨Z1025,Z4753,Z1025,Z1025⟩,⟨(R (R Z1629 u16 16) u64 64),Z5347,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u104 Z2475 104),Z6588,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R u88 Z382 88),Z3774,Z7821,(R u88 Z382 88)⟩,⟨(R u88 Z1234 88),Z4911,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u104 Z1855 104),(R (R Z5540 u62 62) u126 126),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u60 Z2639 60),Z6851,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z561,Z4136,Z561,Z561⟩,⟨Z1360,Z5059,Z1360,Z1360⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z5784 u62 62) u126 126),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u49 Z2895 49),Z7104,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3393,(R (R Z7441 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z908,Z4492,Z908,Z908⟩,⟨(R u93 Z1484 93),Z5218,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z265,Z3617,(R Z7631 u64 64),Z265⟩,⟨(R u93 Z1077 93),Z4775,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5380 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),Z6704,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u42 Z466 42),Z3858,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u88 Z1250 88),Z4941,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨Z1924,Z5602,Z1924,Z1924⟩,⟨(R Z2680 u124 124),Z6904,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4184 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1391,(R (R Z5086 u62 62) u126 126),Z1391,Z1391⟩,⟨Z2198,Z5980,Z2198,Z2198⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7191 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3458,(R (R Z7459 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z960,Z4573,Z960,Z960⟩,⟨(R u29 Z1501 29),Z5248,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2333 45),(R Z6400 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z295,Z3654,(R Z7726 u64 64),Z295⟩,⟨(R u88 Z1133 88),(R (R Z4811 u62 62) u126 126),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1791 u39 39),Z5439,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2550 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z510 u106 106),Z3983,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1304,Z4973,Z1304,Z1304⟩,⟨Z1968,Z5657,Z1968,Z1968⟩,⟨(R Z2784 u126 126),Z6987,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4247 u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1412,Z5110,Z1412,Z1412⟩,⟨Z2232,Z6068,Z2232,Z2232⟩,⟨(R (R Z3050 u124 124) u127 127),Z7259,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u60 Z3060 60),(R Z7277 u64 64),(R u1 Z9 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4266,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1417 60),Z5117,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2239,(R (R Z6110 u16 16) u80 80),Z2239,Z2239⟩⟩,⟨⟨Z152,Z3465,(R (R Z7471 u16 16) u80 80),Z152⟩,⟨Z984,(R (R Z4584 u62 62) u126 126),Z984,Z984⟩,⟨(R u29 Z1508 29),Z5262,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),Z6424,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z302,Z3675,Z7734,Z302⟩,⟨Z1148,Z4827,Z1148,Z1148⟩,⟨Z1815,Z5449,Z1815,Z1815⟩,⟨(R u113 Z2555 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z519,Z4016,Z519,Z519⟩,⟨Z1321,Z4981,Z1321,Z1321⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5666,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u63 Z2792 63),Z6995,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7396 u64 64),(R u65 Z34 65)⟩,⟨Z722,Z4356,Z722,Z722⟩,⟨(R u60 Z1433 60),Z5144,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 (R u42 Z2256 42) 60),Z6260,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩⟩,⟨⟨Z183,Z3528,(R (R (R Z7488 u16 16) u64 64) u80 80),Z183⟩,⟨(R Z1011 u24 24),(R (R Z4715 u62 62) u126 126),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5315,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2435,Z6536,Z2435,Z2435⟩⟩,⟨⟨(R u103 Z345 103),Z3756,Z7777,(R u103 Z345 103)⟩,⟨(R u88 Z1183 88),(R (R Z4866 u62 62) u126 126),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z1844 u40 40),Z5510,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2603 113),Z6832,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z547,Z4086,Z547,Z547⟩,⟨Z1348,(R (R Z5019 u62 62) u126 126),Z1348,Z1348⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5738,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u88 Z2873 88),(R (R Z7072 u16 16) u80 80),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,(R (R Z7418 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4431,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1464 u124 124),Z5196,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2297 45),(R (R Z6324 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z244,Z3577,Z7581,Z244⟩,⟨Z1030,Z4758,Z1030,Z1030⟩,⟨Z1639,Z5358,Z1639,Z1639⟩,⟨(R u113 Z2506 113),Z6640,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3818,(R Z7831 u64 64),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u88 Z1239 88),Z4923,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1860,(R (R Z5575 u62 62) u126 126),Z1860,Z1860⟩,⟨(R u60 Z2648 60),Z6867,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z567,Z4151,Z567,Z567⟩,⟨Z1375,Z5067,Z1375,Z1375⟩,⟨(R u42 Z2150 42),(R (R Z5855 u62 62) u126 126),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u113 Z2933 113),(R Z7127 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3413,(R (R Z7447 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z931,Z4516,Z931,Z931⟩,⟨(R u93 Z1489 93),Z5229,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),Z6352,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z282,Z3633,(R Z7704 u64 64),Z282⟩,⟨Z1102,Z4788,Z1102,Z1102⟩,⟨Z1750,Z5408,Z1750,Z1750⟩,⟨(R u49 Z2523 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z480,Z3866,Z480,Z480⟩,⟨(R u29 Z1255 29),(R (R Z4950 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1947 u40 40),(R (R Z5615 u62 62) u126 126),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2744,(R (R Z6936 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z594,Z4200,Z594,Z594⟩,⟨Z1400,Z5092,Z1400,Z1400⟩,⟨Z2217,Z6004,Z2217,Z2217⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7197 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 Z3067 60),(R Z7291 u64 64),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4275,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1421,Z5123,Z1421,Z1421⟩,⟨(R u42 Z2243 42),Z6128,(R u42 Z2243 42),(R u42 Z2243 42)⟩⟩,⟨⟨Z162,Z3493,(R (R Z7476 u16 16) u80 80),Z162⟩,⟨Z989,Z4607,Z989,Z989⟩,⟨(R u93 Z1531 93),Z5268,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),Z6440,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3710,Z7748,(R Z323 u39 39)⟩,⟨Z1165,(R (R Z4836 u62 62) u126 126),Z1165,Z1165⟩,⟨Z1822,Z5459,Z1822,Z1822⟩,⟨Z2574,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z533,(R (R Z4043 u62 62) u126 126),Z533,Z533⟩,⟨Z1329,(R (R Z4989 u62 62) u126 126),Z1329,Z1329⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R Z5678 u62 62) u126 126),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R Z2810 u39 39),Z7016,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7402 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z747 u16 16),(R (R Z4364 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1442,(R (R Z5155 u62 62) u126 126),Z1442,Z1442⟩,⟨(R u60 Z2261 60),(R (R Z6298 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z188,Z3536,Z7516,Z188⟩,⟨Z1017,Z4737,Z1017,Z1017⟩,⟨(R u93 Z1582 93),Z5328,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6556,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z354,Z3761,Z7784,Z354⟩,⟨Z1200,Z4894,Z1200,Z1200⟩,⟨Z1848,Z5526,Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z6839,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z554,(R (R Z4115 u62 62) u126 126),Z554,Z554⟩,⟨Z1353,Z5042,Z1353,Z1353⟩,⟨(R u104 Z2068 104),(R (R Z5745 u62 62) u126 126),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u88 Z2881 88),(R (R Z7077 u16 16) u80 80),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3339,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨Z883,(R (R Z4462 u62 62) u126 126),Z883,Z883⟩,⟨(R u29 Z1470 29),Z5204,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2302 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z256,Z3594,(R Z7596 u64 64),Z256⟩,⟨Z1035,(R (R Z4766 u62 62) u126 126),Z1035,Z1035⟩,⟨(R u88 Z1650 88),Z5364,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2510 113),Z6656,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3826,(R Z7839 u64 64),(R u65 Z434 65)⟩,⟨(R u88 Z1243 88),Z4931,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z1864,Z5587,Z1864,Z1864⟩,⟨Z2670,Z6875,Z2670,Z2670⟩⟩,⟨⟨Z574,Z4166,Z574,Z574⟩,⟨Z1382,Z5073,Z1382,Z1382⟩,⟨(R u42 Z2157 42),Z5960,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u60 (R u42 Z2949 42) 60),Z7156,(R u60 (R u42 Z2949 42) 60),(R u60 (R u42 Z2949 42) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3434,(R (R Z7451 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z936,(R (R Z4545 u62 62) u126 126),Z936,Z936⟩,⟨(R u93 Z1493 93),Z5237,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z6368,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z287,Z3642,Z7716,Z287⟩,⟨(R Z1118 u24 24),(R (R Z4797 u62 62) u126 126),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1762 u106 106),Z5426,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2527 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z496,Z3881,Z496,Z496⟩,⟨(R u29 Z1267 29),Z4955,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u104 Z1954 104),Z5639,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2753,(R (R Z6941 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z601,Z4212,Z601,Z601⟩,⟨Z1404,Z5098,Z1404,Z1404⟩,⟨Z2222,Z6016,Z2222,Z2222⟩,⟨(R u60 Z3009 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u60 Z3074 60) u64 64),(R (R Z7302 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z694 u16 16),Z4300,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1425,Z5129,Z1425,Z1425⟩,⟨(R u60 Z2248 60),Z6184,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z166,Z3501,(R (R Z7480 u16 16) u80 80),Z166⟩,⟨Z997,(R (R Z4685 u62 62) u126 126),Z997,Z997⟩,⟨(R u29 Z1554 29),Z5280,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z6500,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z331,Z3719,Z7754,Z331⟩,⟨(R Z1171 u24 24),Z4845,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1832,(R (R Z5471 u62 62) u126 126),Z1832,Z1832⟩,⟨(R u49 Z2579 49),Z6800,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z537,Z4056,Z537,Z537⟩,⟨Z1336,Z4997,Z1336,Z1336⟩,⟨(R u103 Z2029 103),Z5698,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2841,(R (R Z7053 u16 16) u80 80),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3316 u124 124) u126 126),(R (R Z7407 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z772 u80 80),Z4378,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1450,(R (R Z5163 u62 62) u126 126),Z1450,Z1450⟩,⟨Z2277,(R (R Z6309 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z192,Z3559,(R Z7530 u64 64),Z192⟩,⟨(R u88 Z1021 88),Z4746,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1606,(R (R Z5338 u62 62) u126 126),Z1606,Z1606⟩,⟨Z2467,Z6576,Z2467,Z2467⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3765,(R Z7796 u64 64),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u88 Z1231 88),Z4907,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1852,Z5533,Z1852,Z1852⟩,⟨(R u113 Z2617 113),(R Z6847 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z558,Z4124,Z558,Z558⟩,⟨Z1357,(R (R Z5052 u62 62) u126 126),Z1357,Z1357⟩,⟨(R u104 Z2076 104),(R (R Z5777 u62 62) u126 126),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 (R u88 Z2885 88) 104),(R Z7094 u64 64),(R u104 (R u88 Z2885 88) 104),(R u104 (R u88 Z2885 88) 104)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3359,(R (R Z7438 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z905,Z4474,Z905,Z905⟩,⟨(R u29 Z1475 29),Z5211,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6340 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z262,Z3614,Z7618,Z262⟩,⟨Z1065,Z4771,Z1065,Z1065⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5376,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6685 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3832,(R Z7847 u64 64),(R u65 Z447 65)⟩,⟨(R u88 Z1247 88),Z4938,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u109 Z1905 109),(R (R Z5596 u62 62) u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2677,(R Z6883 u64 64),Z2677,Z2677⟩⟩,⟨⟨Z581,Z4176,Z581,Z581⟩,⟨Z1388,Z5082,Z1388,Z1388⟩,⟨(R u42 Z2162 42),(R (R Z5972 u16 16) u80 80),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u60 (R u42 Z2962 42) 60),(R (R Z7173 u16 16) u80 80),(R u60 (R u42 Z2962 42) 60),(R u60 (R u42 Z2962 42) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3454,(R (R Z7456 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z957,Z4555,Z957,Z957⟩,⟨(R u93 Z1498 93),Z5243,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,Z6388,Z2329,Z2329⟩⟩,⟨⟨Z292,Z3649,Z7721,Z292⟩,⟨(R u88 Z1124 88),Z4804,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1787 u39 39),Z5434,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2531 49),(R Z6778 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z507 u106 106),Z3885,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u93 Z1287 93),Z4962,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 Z1963 104),(R (R Z5648 u62 62) u126 126),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2781 u126 126),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z611,Z4232,Z611,Z611⟩,⟨Z1409,Z5105,Z1409,Z1409⟩,⟨Z2229,(R Z6028 u64 64),Z2229,Z2229⟩,⟨(R (R Z3047 u124 124) u127 127),Z7250,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u109 (R u93 Z3150 93) 109),(R Z7369 u64 64),(R u65 Z29 65)⟩,⟨(R Z718 u80 80),Z4316,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u60 Z1429 60),Z5138,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2252 60),Z6220,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z176,Z3508,(R (R Z7484 u16 16) u80 80),Z176⟩,⟨Z1004,(R (R Z4702 u62 62) u126 126),Z1004,Z1004⟩,⟨(R u29 Z1564 29),(R (R Z5301 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),Z6524,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3737,(R Z7765 u64 64),(R u103 Z341 103)⟩,⟨(R u88 Z1179 88),(R (R Z4857 u62 62) u126 126),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1839 u40 40),(R (R Z5497 u62 62) u126 126),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2589 49),Z6807,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z543,Z4070,Z543,Z543⟩,⟨Z1344,Z5007,Z1344,Z1344⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5712,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z7067 u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3320,(R (R Z7412 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4414 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1460,(R (R Z5185 u62 62) u126 126),Z1460,Z1460⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z6314 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3570,(R Z7556 u64 64),(R u65 Z221 65)⟩,⟨(R u88 Z1026 88),Z4754,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5348,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u104 Z2478 104),Z6592,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R u88 Z385 88),Z3793,(R Z7822 u64 64),(R u88 Z385 88)⟩,⟨(R u88 Z1235 88),Z4915,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u104 Z1856 104),Z5542,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2644,(R Z6855 u64 64),Z2644,Z2644⟩⟩,⟨⟨Z562,Z4138,Z562,Z562⟩,⟨Z1362,Z5060,Z1362,Z1362⟩,⟨(R u45 (R u42 Z2089 42) 45),Z5803,(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,⟨(R u49 Z2908 49),Z7105,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3394,(R (R Z7442 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z920,Z4500,Z920,Z920⟩,⟨(R u93 Z1485 93),(R (R Z5220 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z267,Z3618,(R Z7632 u64 64),Z267⟩,⟨(R u93 Z1082 93),Z4779,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5385,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6706 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z471,Z3859,Z471,Z471⟩,⟨(R u88 Z1251 88),Z4942,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z1934,Z5603,Z1934,Z1934⟩,⟨(R u49 Z2682 49),Z6912,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z588 u16 16),Z4190,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1392,Z5088,Z1392,Z1392⟩,⟨Z2199,Z5986,Z2199,Z2199⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7192 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨Z141,Z3460,(R (R (R Z7460 u16 16) u64 64) u80 80),Z141⟩,⟨Z962,Z4575,Z962,Z962⟩,⟨(R u29 Z1502 29),Z5249,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z6406,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩⟩,⟨⟨Z296,Z3656,(R Z7729 u64 64),Z296⟩,⟨(R u88 Z1134 88),Z4815,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u103 Z1796 103),(R (R Z5441 u62 62) u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2551 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z511 u106 106),Z3988,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1307,Z4974,Z1307,Z1307⟩,⟨Z1969,Z5658,Z1969,Z1969⟩,⟨(R Z2785 u126 126),Z6989,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z615,(R (R Z4248 u62 62) u126 126),Z615,Z615⟩,⟨Z1413,Z5111,Z1413,Z1413⟩,⟨Z2235,Z6074,Z2235,Z2235⟩,⟨(R Z3051 u127 127),Z7262,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u60 Z3061 60),Z7280,(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4268,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1418,Z5118,Z1418,Z1418⟩,⟨Z2240,(R (R Z6112 u16 16) u80 80),Z2240,Z2240⟩⟩,⟨⟨Z158,Z3467,(R (R Z7472 u16 16) u80 80),Z158⟩,⟨Z985,Z4598,Z985,Z985⟩,⟨(R u93 Z1527 93),Z5263,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2364 109),Z6426,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z305,Z3679,Z7735,Z305⟩,⟨Z1160,Z4828,Z1160,Z1160⟩,⟨Z1818,(R (R Z5452 u62 62) u126 126),Z1818,Z1818⟩,⟨(R u113 Z2556 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z522,Z4036,Z522,Z522⟩,⟨Z1322,Z4982,Z1322,Z1322⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z5670 u62 62) u126 126),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u63 Z2796 63),Z6999,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩⟩,⟨⟨⟨Z35,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7398 u16 16) u80 80),Z35⟩,⟨Z724,(R (R Z4361 u62 62) u126 126),Z724,Z724⟩,⟨Z1434,(R (R Z5146 u62 62) u126 126),Z1434,Z1434⟩,⟨(R u42 Z2257 42),Z6268,(R u42 Z2257 42),(R u42 Z2257 42)⟩⟩,⟨⟨Z184,Z3531,Z7490,Z184⟩,⟨(R Z1014 u24 24),(R (R Z4716 u62 62) u126 126),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5316,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6544,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R u103 Z346 103),Z3758,Z7779,(R u103 Z346 103)⟩,⟨(R u88 Z1184 88),Z4871,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u104 Z1845 104),Z5516,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2604 113),Z6833,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z548,Z4100,Z548,Z548⟩,⟨Z1349,Z5023,Z1349,Z1349⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5739,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u104 (R u88 Z2876 88) 104),(R (R Z7073 u16 16) u80 80),(R u104 (R u88 Z2876 88) 104),(R u104 (R u88 Z2876 88) 104)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3333,(R (R Z7419 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4432,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1465 u124 124),Z5197,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2298 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z247,Z3585,Z7582,Z247⟩,⟨(R u88 Z1032 88),Z4759,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u88 Z1641 88),Z5359,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2507 113),Z6644,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3820,(R Z7832 u64 64),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u88 Z1240 88),Z4924,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u104 Z1861 104),Z5577,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2651,(R Z6868 u64 64),Z2651,Z2651⟩⟩,⟨⟨Z568,Z4152,Z568,Z568⟩,⟨Z1376,Z5068,Z1376,Z1376⟩,⟨(R u42 Z2151 42),(R (R Z5858 u62 62) u126 126),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u113 Z2934 113),Z7152,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3422,(R (R Z7448 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z932,Z4518,Z932,Z932⟩,⟨(R u93 Z1490 93),Z5230,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z6360,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z283,Z3635,Z7712,Z283⟩,⟨Z1114,Z4789,Z1114,Z1114⟩,⟨(R Z1759 u106 106),(R (R Z5410 u62 62) u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2524 49),Z6735,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z486,Z3868,Z486,Z486⟩,⟨(R u29 Z1260 29),Z4952,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z1948 u40 40),Z5620,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2746,(R (R Z6937 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z595,Z4202,Z595,Z595⟩,⟨Z1401,Z5093,Z1401,Z1401⟩,⟨Z2218,Z6006,Z2218,Z2218⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7198 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 Z3068 60),(R (R Z7296 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z671,Z4276,Z671,Z671⟩,⟨(R u60 Z1422 60),(R (R Z5125 u62 62) u126 126),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 (R u42 Z2245 42) 60),Z6132,(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩⟩,⟨⟨Z163,Z3495,(R (R Z7477 u16 16) u80 80),Z163⟩,⟨Z991,(R (R Z4614 u62 62) u126 126),Z991,Z991⟩,⟨(R u93 Z1532 93),Z5272,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6444,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R Z326 u39 39),Z3712,Z7749,(R Z326 u39 39)⟩,⟨Z1167,Z4838,Z1167,Z1167⟩,⟨Z1826,(R (R Z5462 u62 62) u126 126),Z1826,Z1826⟩,⟨Z2575,Z6793,Z2575,Z2575⟩⟩,⟨⟨Z534,(R (R Z4044 u62 62) u126 126),Z534,Z534⟩,⟨Z1330,Z4991,Z1330,Z1330⟩,⟨(R u104 (R u103 Z2012 103) 104),Z5693,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u103 Z2823 103),Z7017,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7404 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z748 u16 16),Z4370,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1444,Z5159,Z1444,Z1444⟩,⟨(R u60 Z2262 60),(R (R Z6300 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z189,Z3540,Z7517,Z189⟩,⟨Z1018,Z4738,Z1018,Z1018⟩,⟨(R u93 Z1590 93),Z5330,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6560,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3762,(R Z7786 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1228 88),(R (R Z4896 u62 62) u126 126),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u104 Z1849 104),Z5527,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2614 113),Z6841,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z555,(R (R Z4116 u62 62) u126 126),Z555,Z555⟩,⟨Z1354,Z5043,Z1354,Z1354⟩,⟨(R u104 Z2070 104),(R (R Z5748 u62 62) u126 126),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u104 (R u88 Z2882 88) 104),(R (R Z7079 u16 16) u80 80),(R u104 (R u88 Z2882 88) 104),(R u104 (R u88 Z2882 88) 104)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3351,(R (R Z7434 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z894,(R (R Z4463 u62 62) u126 126),Z894,Z894⟩,⟨(R u29 Z1471 29),(R (R Z5206 u62 62) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2303 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z257,Z3595,(R Z7604 u64 64),Z257⟩,⟨Z1039,Z4768,Z1039,Z1039⟩,⟨(R Z1655 u80 80),Z5367,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2511 113),Z6664,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3827,Z7840,(R u65 Z440 65)⟩,⟨(R u88 Z1244 88),Z4932,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z1868,Z5588,Z1868,Z1868⟩,⟨Z2673,(R Z6877 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z575,Z4167,Z575,Z575⟩,⟨Z1383,Z5074,Z1383,Z1383⟩,⟨(R u42 Z2158 42),Z5964,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u60 Z2950 60),(R Z7157 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3436,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z118 65)⟩,⟨Z941,(R (R Z4546 u62 62) u126 126),Z941,Z941⟩,⟨(R u93 Z1494 93),Z5238,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),Z6376,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z288,Z3644,(R Z7717 u64 64),Z288⟩,⟨(R Z1119 u24 24),Z4800,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1763 u106 106),(R (R Z5429 u62 62) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2528 49),(R Z6763 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z497,Z3882,Z497,Z497⟩,⟨Z1278,Z4957,Z1278,Z1278⟩,⟨Z1957,(R (R Z5641 u62 62) u126 126),Z1957,Z1957⟩,⟨(R Z2755 u62 62),(R (R Z6942 u16 16) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z605,Z4215,Z605,Z605⟩,⟨Z1406,(R (R Z5100 u62 62) u126 126),Z1406,Z1406⟩,⟨Z2223,Z6020,Z2223,Z2223⟩,⟨(R u63 Z3012 63),Z7220,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u60 Z3075 60) u64 64),(R (R Z7305 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z695 u16 16),(R (R Z4306 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u60 Z1426 60),Z5132,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2249,Z6192,Z2249,Z2249⟩⟩,⟨⟨Z167,Z3503,(R (R Z7481 u16 16) u80 80),Z167⟩,⟨Z998,(R (R Z4686 u62 62) u126 126),Z998,Z998⟩,⟨(R u29 Z1555 29),Z5281,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6508,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z334,Z3722,Z7756,Z334⟩,⟨(R Z1172 u24 24),(R (R Z4847 u62 62) u126 126),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1833,Z5476,Z1833,Z1833⟩,⟨(R u49 Z2586 49),Z6801,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z539,Z4060,Z539,Z539⟩,⟨Z1337,(R (R Z5000 u62 62) u126 126),Z1337,Z1337⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z5700 u62 62) u126 126),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7055,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3317,(R (R Z7408 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z773 u80 80),Z4386,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1451,Z5179,Z1451,Z1451⟩,⟨Z2286,(R (R Z6310 u16 16) u80 80),Z2286,Z2286⟩⟩,⟨⟨Z193,Z3563,Z7547,Z193⟩,⟨(R u88 Z1022 88),(R (R Z4749 u62 62) u126 126),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5340,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u104 Z2469 104),Z6580,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3767,Z7818,(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u88 Z1232 88),Z4908,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1853,Z5536,Z1853,Z1853⟩,⟨Z2628,Z6849,Z2628,Z2628⟩⟩,⟨⟨Z559,Z4126,Z559,Z559⟩,⟨Z1358,Z5057,Z1358,Z1358⟩,⟨(R u104 Z2082 104),Z5779,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u104 (R u88 Z2886 88) 104),Z7096,(R u104 (R u88 Z2886 88) 104),(R u104 (R u88 Z2886 88) 104)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3385,(R (R Z7439 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z906,Z4475,Z906,Z906⟩,⟨(R u29 Z1477 29),Z5213,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z263,Z3615,(R Z7622 u64 64),Z263⟩,⟨(R u93 Z1070 93),Z4772,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5377,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6688 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z455,Z3841,(R Z7851 u64 64),Z455⟩,⟨(R u88 Z1248 88),Z4939,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R u109 Z1906 109),Z5598,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2678 u124 124),(R (R Z6886 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z585,(R (R Z4182 u62 62) u126 126),Z585,Z585⟩,⟨Z1389,Z5083,Z1389,Z1389⟩,⟨Z2189,Z5974,Z2189,Z2189⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7188 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3455,(R (R Z7457 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z958,Z4567,Z958,Z958⟩,⟨(R u93 Z1499 93),(R (R Z5245 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z6392,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩⟩,⟨⟨Z293,Z3651,(R Z7722 u64 64),Z293⟩,⟨(R u88 Z1125 88),Z4808,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1788 u39 39),Z5437,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2532 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z508 u106 106),Z3886,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u93 Z1292 93),(R (R Z4964 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 Z1964 104),Z5653,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R Z2782 u126 126),Z6961,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z612 u80 80),Z4240,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1410,Z5106,Z1410,Z1410⟩,⟨Z2230,(R (R Z6041 u16 16) u80 80),Z2230,Z2230⟩,⟨(R (R Z3048 u124 124) u127 127),Z7251,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u109 (R u93 Z3151 93) 109),Z7381,(R u65 Z30 65)⟩,⟨(R Z719 u80 80),Z4318,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1430,Z5139,Z1430,Z1430⟩,⟨(R u42 Z2253 42),Z6224,(R u42 Z2253 42),(R u42 Z2253 42)⟩⟩,⟨⟨Z178,Z3512,(R (R (R Z7485 u16 16) u64 64) u80 80),Z178⟩,⟨Z1005,(R (R Z4703 u62 62) u126 126),Z1005,Z1005⟩,⟨(R u29 Z1565 29),(R (R Z5305 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6528,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3738,(R Z7767 u64 64),(R u103 Z342 103)⟩,⟨(R u88 Z1180 88),Z4859,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1840 u40 40),Z5499,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2590 49),Z6812,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z544,Z4076,Z544,Z544⟩,⟨Z1345,Z5008,Z1345,Z1345⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z5715 u62 62) u126 126),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u104 Z2869 104),(R (R Z7068 u16 16) u80 80),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3321,(R (R Z7414 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4415 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1461 u124 124),(R (R Z5188 u62 62) u126 126),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z6316 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3572,(R Z7560 u64 64),(R u65 Z226 65)⟩,⟨(R u88 Z1027 88),Z4755,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5350 u62 62) u126 126),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2484 u80 80),Z6596,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3794,Z7824,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 Z1236 88),Z4916,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u104 Z1857 104),(R (R Z5549 u62 62) u126 126),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u60 Z2645 60),Z6863,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z563,Z4143,Z563,Z563⟩,⟨Z1368,Z5061,Z1368,Z1368⟩,⟨(R u109 Z2121 109),(R (R Z5805 u62 62) u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2916 u61 61),Z7121,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3395,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z100 1)⟩,⟨Z923,(R (R Z4506 u62 62) u126 126),Z923,Z923⟩,⟨(R u93 Z1486 93),Z5224,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z275,Z3619,Z7690,Z275⟩,⟨(R u93 Z1083 93),Z4780,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5388 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6708 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u42 Z472 42),Z3860,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u88 Z1252 88),Z4946,(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨Z1943,Z5604,Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4192,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1394,Z5089,Z1394,Z1394⟩,⟨Z2209,Z5988,Z2209,Z2209⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7193 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩⟩,⟨⟨⟨Z146,Z3462,(R (R Z7468 u16 16) u80 80),Z146⟩,⟨Z967,(R (R Z4581 u62 62) u126 126),Z967,Z967⟩,⟨(R u29 Z1503 29),Z5253,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u42 Z2336 42) 45),Z6408,(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩⟩,⟨⟨Z297,Z3671,Z7730,Z297⟩,⟨(R u88 Z1135 88),Z4821,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u103 Z1798 103),Z5443,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2552 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z512,Z3995,Z512,Z512⟩,⟨Z1309,(R (R Z4977 u62 62) u126 126),Z1309,Z1309⟩,⟨Z1975,Z5659,Z1975,Z1975⟩,⟨(R Z2786 u126 126),(R Z6991 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z616 u80 80),Z4254,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1414,(R (R Z5113 u62 62) u126 126),Z1414,Z1414⟩,⟨Z2236,Z6076,Z2236,Z2236⟩,⟨(R u60 Z3054 60),Z7272,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u60 Z3062 60),(R Z7282 u64 64),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4270,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1419,Z5121,Z1419,Z1419⟩,⟨Z2241,Z6116,Z2241,Z2241⟩⟩,⟨⟨Z159,Z3488,(R (R (R Z7473 u16 16) u64 64) u80 80),Z159⟩,⟨Z986,Z4600,Z986,Z986⟩,⟨(R u93 Z1528 93),Z5264,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6428,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z308,Z3707,Z7736,Z308⟩,⟨Z1161,Z4829,Z1161,Z1161⟩,⟨Z1820,Z5455,Z1820,Z1820⟩,⟨(R u113 Z2557 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z524,(R (R Z4041 u62 62) u126 126),Z524,Z524⟩,⟨Z1323,Z4985,Z1323,Z1323⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5674,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u63 Z2802 63),Z7002,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3310,(R (R Z7400 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z745 u16 16),(R (R Z4362 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1440,Z5148,Z1440,Z1440⟩,⟨(R u60 (R u42 Z2258 42) 60),(R (R Z6294 u16 16) u80 80),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩⟩,⟨⟨Z185,Z3533,Z7495,Z185⟩,⟨(R Z1015 u24 24),Z4733,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u93 Z1580 93),Z5322,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6548,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z347,Z3759,(R Z7781 u64 64),Z347⟩,⟨Z1186,(R (R Z4874 u62 62) u126 126),Z1186,Z1186⟩,⟨Z1846,(R (R Z5519 u62 62) u126 126),Z1846,Z1846⟩,⟨(R u113 Z2605 113),Z6834,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z550,Z4108,Z550,Z550⟩,⟨Z1350,Z5025,Z1350,Z1350⟩,⟨(R u104 (R u103 Z2066 103) 104),(R (R Z5741 u62 62) u126 126),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R u88 Z2879 88),(R (R Z7075 u16 16) u80 80),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3335,(R (R Z7420 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4434,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1468 29),Z5198,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z250,Z3589,Z7583,Z250⟩,⟨(R u88 Z1033 88),Z4763,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u88 Z1643 88),(R (R Z5361 u62 62) u126 126),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2508 113),Z6648,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3823,Z7834,(R u1 Z408 1)⟩,⟨(R u88 Z1241 88),Z4926,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u104 Z1862 104),(R (R Z5579 u62 62) u126 126),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2664,Z6869,Z2664,Z2664⟩⟩,⟨⟨Z569,Z4154,Z569,Z569⟩,⟨Z1380,Z5069,Z1380,Z1380⟩,⟨(R u42 Z2152 42),(R (R Z5864 u62 62) u126 126),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u113 Z2939 113),Z7153,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3424,(R (R Z7449 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z933,Z4532,Z933,Z933⟩,⟨(R u93 Z1491 93),(R (R Z5233 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),Z6364,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z284,Z3639,Z7713,Z284⟩,⟨(R Z1116 u24 24),Z4794,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1760 u106 106),(R (R Z5413 u62 62) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2525 49),Z6742,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z488,Z3875,Z488,Z488⟩,⟨(R u29 Z1261 29),Z4953,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z1950 u40 40),Z5621,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2747,(R (R Z6939 u16 16) u80 80),Z2747,Z2747⟩⟩,⟨⟨Z599,Z4208,Z599,Z599⟩,⟨Z1402,Z5096,Z1402,Z1402⟩,⟨Z2219,Z6008,Z2219,Z2219⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7199 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u60 Z3072 60),(R (R Z7298 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z692 u16 16),Z4278,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u60 Z1423 60),Z5127,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u42 Z2246 42),Z6136,(R u42 Z2246 42),(R u42 Z2246 42)⟩⟩,⟨⟨Z164,Z3498,(R (R (R Z7478 u16 16) u64 64) u80 80),Z164⟩,⟨Z992,(R (R Z4615 u62 62) u126 126),Z992,Z992⟩,⟨(R u93 Z1534 93),(R (R Z5275 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2386 45),(R Z6448 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z328,Z3715,Z7752,Z328⟩,⟨(R Z1169 u24 24),Z4839,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1827,Z5464,Z1827,Z1827⟩,⟨(R u49 Z2576 49),Z6795,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z535,Z4050,Z535,Z535⟩,⟨Z1333,Z4993,Z1333,Z1333⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5694,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R Z2835 u127 127),(R Z7035 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3314 u126 126) u127 127),(R (R Z7405 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z767,Z4372,Z767,Z767⟩,⟨Z1445,Z5160,Z1445,Z1445⟩,⟨Z2273,(R (R Z6306 u16 16) u80 80),Z2273,Z2273⟩⟩,⟨⟨Z190,Z3542,Z7519,Z190⟩,⟨Z1019,Z4740,Z1019,Z1019⟩,⟨(R u93 Z1591 93),Z5335,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6564,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3763,(R Z7790 u64 64),(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 Z1229 88),(R (R Z4899 u62 62) u126 126),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u104 Z1850 104),(R (R Z5530 u62 62) u126 126),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2615 113),Z6842,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z556,Z4122,Z556,Z556⟩,⟨Z1355,(R (R Z5045 u62 62) u126 126),Z1355,Z1355⟩,⟨(R u104 Z2072 104),Z5756,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u104 Z2883 104),(R (R Z7080 u16 16) u80 80),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩⟩,⟨⟨⟨Z87,Z3352,(R (R Z7435 u16 16) u80 80),Z87⟩,⟨Z898,(R (R Z4464 u62 62) u126 126),Z898,Z898⟩,⟨(R u29 Z1473 29),Z5208,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2305 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z259,Z3596,Z7615,Z259⟩,⟨Z1042,Z4769,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5368,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6672 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3829,(R Z7841 u64 64),(R u65 Z441 65)⟩,⟨(R u88 Z1245 88),Z4933,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1871,Z5593,Z1871,Z1871⟩,⟨(R Z2675 u124 124),(R Z6880 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z579,Z4171,Z579,Z579⟩,⟨Z1384,Z5075,Z1384,Z1384⟩,⟨(R u42 Z2159 42),Z5968,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u42 Z2956 42),Z7161,(R u42 Z2956 42),(R u42 Z2956 42)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3451,(R (R Z7454 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z942,(R (R Z4547 u62 62) u126 126),Z942,Z942⟩,⟨(R u93 Z1495 93),Z5241,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),Z6378,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z290,Z3645,Z7718,Z290⟩,⟨(R Z1121 u24 24),Z4802,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1765,Z5432,Z1765,Z1765⟩,⟨(R u49 Z2529 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z499,Z3883,Z499,Z499⟩,⟨(R u93 Z1281 93),Z4960,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 Z1961 104),Z5643,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2770,(R (R Z6943 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z606,Z4220,Z606,Z606⟩,⟨Z1407,Z5103,Z1407,Z1407⟩,⟨Z2224,Z6024,Z2224,Z2224⟩,⟨(R u63 Z3018 63),(R Z7247 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u60 Z3077 60) u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨Z696,(R (R Z4308 u62 62) u126 126),Z696,Z696⟩,⟨Z1427,Z5133,Z1427,Z1427⟩,⟨(R u60 Z2250 60),Z6200,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z172,Z3505,(R (R (R Z7482 u16 16) u64 64) u80 80),Z172⟩,⟨Z999,(R (R Z4687 u62 62) u126 126),Z999,Z999⟩,⟨(R u29 Z1556 29),(R (R Z5283 u62 62) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z6510,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u103 Z335 103),Z3733,(R Z7758 u64 64),(R u103 Z335 103)⟩,⟨(R Z1173 u24 24),Z4849,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1834,(R (R Z5479 u62 62) u126 126),Z1834,Z1834⟩,⟨(R u49 Z2587 49),Z6803,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z541,Z4062,Z541,Z541⟩,⟨Z1342,Z5003,Z1342,Z1342⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z5703 u62 62) u126 126),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),Z7057,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3318,(R (R Z7409 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z774 u80 80),Z4400,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1453,(R (R Z5181 u62 62) u126 126),Z1453,Z1453⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6312 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩⟩,⟨⟨Z194,Z3564,Z7552,Z194⟩,⟨Z1023,Z4751,Z1023,Z1023⟩,⟨(R (R Z1628 u24 24) u64 64),Z5341,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u104 Z2472 104),Z6584,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z380,Z3773,Z7820,Z380⟩,⟨(R u88 Z1233 88),Z4910,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z1854,Z5537,Z1854,Z1854⟩,⟨(R u60 Z2637 60),Z6850,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z560,Z4134,Z560,Z560⟩,⟨Z1359,Z5058,Z1359,Z1359⟩,⟨Z2083,(R (R Z5781 u62 62) u126 126),Z2083,Z2083⟩,⟨Z2893,Z7101,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3392,(R (R Z7440 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z907,Z4491,Z907,Z907⟩,⟨(R (R u29 Z1483 29) u61 61),Z5217,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2314 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z264,Z3616,(R Z7626 u64 64),Z264⟩,⟨(R u93 Z1076 93),Z4773,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5378,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),Z6692,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z459,Z3854,(R Z7852 u64 64),Z459⟩,⟨(R u88 Z1249 88),Z4940,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5599,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2679 u124 124),(R (R Z6902 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4183 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1390,Z5084,Z1390,Z1390⟩,⟨Z2197,Z5978,Z2197,Z2197⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7189 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3456,(R (R Z7458 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z959,Z4568,Z959,Z959⟩,⟨Z1500,Z5247,Z1500,Z1500⟩,⟨(R u45 Z2331 45),Z6396,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z294,Z3652,Z7724,Z294⟩,⟨(R u88 Z1132 88),Z4809,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1789,Z5438,Z1789,Z1789⟩,⟨(R u113 Z2549 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z509 u106 106),Z3975,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1293 93),Z4968,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 Z1966 104),Z5654,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2783,Z6964,Z2783,Z2783⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4246 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1411,Z5109,Z1411,Z1411⟩,⟨Z2231,Z6052,Z2231,Z2231⟩,⟨(R Z3049 u124 124),Z7258,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7382 u64 64),(R u65 Z31 65)⟩,⟨(R Z720 u80 80),Z4326,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u60 Z1431 60),Z5142,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 (R u42 Z2254 42) 60),(R Z6232 u64 64),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩⟩,⟨⟨Z181,Z3525,(R (R Z7486 u16 16) u80 80),Z181⟩,⟨Z1009,(R (R Z4704 u62 62) u126 126),Z1009,Z1009⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5308 u62 62) u126 126),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2421 109),(R Z6529 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z343,Z3739,(R Z7768 u64 64),Z343⟩,⟨(R u88 Z1181 88),Z4863,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1842,(R (R Z5501 u62 62) u126 126),Z1842,Z1842⟩,⟨(R u49 Z2591 49),Z6813,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z545,Z4083,Z545,Z545⟩,⟨Z1346,(R (R Z5010 u62 62) u126 126),Z1346,Z1346⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5719,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2871,(R (R Z7069 u16 16) u80 80),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3323,(R (R Z7416 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4416 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1462 u124 124),Z5193,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2293 u124 124),(R (R Z6321 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3574,(R Z7565 u64 64),(R u65 Z227 65)⟩,⟨(R u88 Z1028 88),Z4756,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5352,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2490 49),(R Z6600 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3799,(R Z7826 u64 64),(R u88 Z391 88)⟩,⟨(R u88 Z1237 88),(R (R Z4919 u62 62) u126 126),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z1858,Z5553,Z1858,Z1858⟩,⟨(R u60 Z2646 60),Z6864,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z564,Z4146,Z564,Z564⟩,⟨Z1369,Z5062,Z1369,Z1369⟩,⟨(R u109 Z2122 109),(R (R Z5809 u62 62) u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),Z7122,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3397,(R (R Z7444 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z926,(R (R Z4507 u62 62) u126 126),Z926,Z926⟩,⟨(R u93 Z1487 93),Z5225,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z276,Z3620,(R Z7696 u64 64),Z276⟩,⟨Z1091,(R (R Z4782 u62 62) u126 126),Z1091,Z1091⟩,⟨(R u42 Z1723 42),Z5403,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2521 113),(R Z6712 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u42 Z475 42),Z3861,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u88 Z1253 88),Z4947,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R Z1945 u40 40),(R (R Z5606 u62 62) u126 126),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2731,(R (R Z6933 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z591 u16 16),Z4194,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1395,Z5090,Z1395,Z1395⟩,⟨Z2210,Z5992,Z2210,Z2210⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7195 u16 16) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z147,Z3463,(R (R Z7469 u16 16) u80 80),Z147⟩,⟨Z979,(R (R Z4582 u62 62) u126 126),Z979,Z979⟩,⟨(R u29 Z1505 29),(R (R Z5256 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2338 45),Z6412,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z299,Z3672,(R Z7731 u64 64),Z299⟩,⟨(R u88 Z1137 88),(R (R Z4824 u62 62) u126 126),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u103 Z1808 103),Z5444,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2553 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z513,Z4011,Z513,Z513⟩,⟨Z1315,Z4979,Z1315,Z1315⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z5661 u62 62) u126 126),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2787,Z6992,Z2787,Z2787⟩⟩,⟨⟨(R Z617 u80 80),Z4258,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1415,Z5115,Z1415,Z1415⟩,⟨Z2237,Z6080,Z2237,Z2237⟩,⟨(R u60 Z3055 60),Z7273,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35842 ok35842)
