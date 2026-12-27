import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s41477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 8560226081394077073430) (lf 57349)) (node (lf 2751766537) (lf 1008906378532118582) (lf 2751766537) (lf 2751766537)) (node (lf 1597507) (lf 9372080988917983051816) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 1130537659237564472) (lf 7315693605) (lf 7315693605))) (node (node (lf 2751602697) (lf 3260771) (lf 1108004266729979942) (lf 2751602697)) (node (lf 96218744414351) (lf 1144052856904466556) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772262603) (lf 9371810776238875213870) (lf 15772262603) (lf 15772262603)) (node (lf 16980484301) (lf 639585918575034376) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957261) (lf 117658683621392) (lf 1044953874765250640) (lf 5435957261)) (node (lf 1499191) (lf 963880277192015888) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 9298059838636526469184) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 1153049057083326472) (lf 2023543) (lf 2023543))) (node (node (lf 1581213) (lf 819749701120606252) (lf 1581213) (lf 1581213)) (node (lf 417819) (lf 7896107269240841109532) (lf 417819) (lf 417819)) (node (lf 8389402717) (lf 1130511268139532302) (lf 8389402717) (lf 8389402717)) (node (lf 17249067201) (lf 8560027918612425900046) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1335443) (lf 3440961) (lf 7231952429390097743908) (lf 1335443)) (node (lf 128105521160357) (lf 963877535526600768) (lf 128105521160357) (lf 128105521160357)) (node (lf 125907840344261) (lf 9371756731943835041836) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 16846094406) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 3342703) (lf 972891881070002232) (lf 11476770955)) (node (lf 4362461201) (lf 819747494782369808) (lf 4362461201) (lf 4362461201)) (node (lf 114912724082829) (lf 7084369478396991160372) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 8559964864919107715080) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147925139) (lf 810733699330375708) (lf 140753864687732) (lf 12147925139)) (node (lf 135802102669463) (lf 6715371533333206204444) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443285653) (lf 8265105225299742343240) (lf 16443285653) (lf 16443285653)) (node (lf 135805189939383) (lf 1153003977374351372) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88255274378863047984037892) (lf 1144008871808360492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575917) (lf 6715389554328785485864) (lf 4362575917) (lf 4362575917)) (node (lf 8523604055) (lf 1130517865612050452) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 1044953870336065550) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 3424585) (lf 1044925280483328036) (lf 10000343173)) (node (lf 11745452171) (lf 1008916280780783688) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 8265042159511796252716) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 138004682965102) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049483) (lf 3441021) (lf 140750642266180) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 1135001672419213328) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027415695) (lf 8265060178308352278580) (lf 14027415695) (lf 14027415695)) (node (lf 15906709713) (lf 7231952413996934955016) (lf 15906709713) (lf 15906709713))) (node (node (lf 14429642887) (lf 1008895937198424092) (lf 14429642887) (lf 14429642887)) (node (lf 4362543159) (lf 9297933718055750565916) (lf 4362543159) (lf 4362543159)) (node (lf 119311441748119) (lf 1130485978969063432) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072827) (lf 9002839847275296391180) (lf 2072827) (lf 2072827))) (node (node (lf 1368103) (lf 1135014320159031342) (lf 1368103) (lf 1368103)) (node (lf 12684992669) (lf 6715425583125804515368) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214430691536) (lf 1130538756467507222) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3408145) (lf 972878684514353172) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617368583) (lf 3490135) (lf 1098997067341004836) (lf 2617368583)) (node (lf 130304812884133) (lf 1144026468625399884) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502109321) (lf 7527082325669036064814) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 1130538762775740532) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961448974183116652550) (lf 107213926793232) (lf 118761215098950) (lf 9961448974183116652550)) (node (lf 134702322573461) (lf 1135006070465789968) (lf 134702322573461) (lf 134702322573461)) (node (lf 1513262256791027728) (lf 8265042165009354391606) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16309182643) (lf 1071931485487415304) (lf 16309182643) (lf 16309182643))) (node (node (lf 1286173) (lf 900812289282998307) (lf 1286173) (lf 1286173)) (node (lf 106115288719529) (lf 9297969746852769595420) (lf 106115288719529) (lf 106115288719529)) (node (lf 1007709) (lf 1130484879725854732) (lf 1007709) (lf 1007709)) (node (lf 9335178535360133824700) (lf 1098997065730392076) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8486322024707362447522) (lf 1008905279020490804) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1564855) (lf 8265006128515753967656) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 137999849930790) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 738672806958759958) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 1153049058022850582) (lf 1106053)) (node (lf 57727112224777) (lf 1135014320695902262) (lf 57727112224777) (lf 57727112224777)) (node (lf 680003) (lf 7379481350381815316524) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 1130517868833275972) (lf 15906709733) (lf 15906709733))) (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 1153056755678101542) (lf 79791760605864921497911300)) (node (lf 131403384938639) (lf 810733698323546128) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 9298059828740921819182) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 1152999579059339272) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1543675923) (lf 138549404860432) (lf 140751985573968) (lf 1543675923)) (node (lf 30239992635415) (lf 963882476215304208) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564352149) (lf 9298077853035035983936) (lf 14564352149) (lf 14564352149)) (node (lf 8523800631) (lf 1153056753664835592) (lf 8523800631) (lf 8523800631))) (node (node (lf 15033958556) (lf 900814488306475052) (lf 15033958556) (lf 15033958556)) (node (lf 1548467) (lf 7896125283639350624284) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 1130531059349127182) (lf 8389369885) (lf 8389369885)) (node (lf 17248821441) (lf 1153011674090078222) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 872488965) (lf 3547567) (lf 8560118002699601379364) (lf 872488965)) (node (lf 1044936279962468516) (lf 1135012670153392192) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 125907571875973) (lf 7896026213243641315372) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927751) (lf 138005084799046) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624500363) (lf 3375481) (lf 1108004267937939512) (lf 13624500363)) (node (lf 4362412049) (lf 963862685005709328) (lf 4362412049) (lf 4362412049)) (node (lf 130306155323589) (lf 9371765743541136310324) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718443) (lf 738665110377365512) (lf 17114718443) (lf 17114718443))) (node (node (lf 12147925125) (lf 878301993364799516) (lf 9076897092324469669996) (lf 12147925125)) (node (lf 135802505322663) (lf 7895963154052764991516) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098997070428668052) (lf 9372081006510169096264) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1112522164304265398) (lf 738667309400621068) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125905692598437) (lf 864786790262095907) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094074909) (lf 7895981175048344272936) (lf 4094074909) (lf 4094074909)) (node (lf 193520556818524) (lf 1130534358286712852) (lf 193520556818524) (lf 193520556818524)) (node (lf 3211529) (lf 1153056754067488782) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 1107975676206039076) (lf 11074117765)) (node (lf 3020251173) (lf 1144024264971190339) (lf 3020251173) (lf 3020251173)) (node (lf 44535120453641) (lf 8265060173910305767468) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257833) (lf 1130533264412213352) (lf 15638257833) (lf 15638257833))) (node (node (lf 112710479093893) (lf 3359103) (lf 8781587035567761784900) (lf 112710479093893)) (node (lf 64325255864357) (lf 864786790262095888) (lf 64325255864357) (lf 64325255864357)) (node (lf 13960298638) (lf 9298122882434240004148) (lf 13960298638) (lf 13960298638)) (node (lf 140753462198504) (lf 8560117987306438590472) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1543675913) (lf 1134992876326379548) (lf 1543675913) (lf 1543675913)) (node (lf 466999) (lf 7084333436405832597532) (lf 466999) (lf 466999)) (node (lf 118761685926038) (lf 1130511267736879112) (lf 118761685926038) (lf 118761685926038)) (node (lf 2072701) (lf 1153029266142167052) (lf 2072701) (lf 2072701))) (node (node (lf 88858040197222780681601030) (lf 819754099167117364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564735) (lf 8264952085320225423400) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 1130511269615927332) (lf 827427) (lf 827427)) (node (lf 3375385) (lf 1153029266679037972) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4765048839) (lf 3440987) (lf 9076843009546522525732) (lf 4765048839)) (node (lf 1062952877763674276) (lf 1135024762163740739) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107132035209) (lf 7084369475098456277038) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792429645) (lf 5460866824533992112136) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1171595) (lf 98960543219728) (lf 1107999865461932102) (lf 1171595)) (node (lf 101716973625493) (lf 918834384642424848) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206729) (lf 8265060179407863906358) (lf 15101206729) (lf 15101206729)) (node (lf 7852679221) (lf 972891877848776712) (lf 7852679221) (lf 7852679221))) (node (node (lf 10478164998020038606860) (lf 963877533915988008) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 101717040857256) (lf 7527091322972686172188) (lf 101717040857256) (lf 101717040857256)) (node (lf 778267) (lf 1130511268005314572) (lf 778267) (lf 778267)) (node (lf 14093884496544902398014) (lf 1153051256375050252) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1384489) (lf 1144013272338382900) (lf 1384489) (lf 1384489)) (node (lf 2089151) (lf 7896107275837910876200) (lf 2089151) (lf 2089151)) (node (lf 1925283) (lf 1130533259983028262) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 747680006213517334) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1153056754604359702) (lf 1597573)) (node (lf 57728185999369) (lf 900825489529700416) (lf 57728185999369) (lf 57728185999369)) (node (lf 1613893) (lf 9297942734051098345516) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1130534361507938372) (lf 16443613413) (lf 16443613413))) (node (node (lf 109960357789828) (lf 3342697) (lf 8560172056890246201400) (lf 109960357789828)) (node (lf 1071961176664260750) (lf 918820090991050768) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162573) (lf 9298077843139431333934) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438291503) (lf 666607516339306504) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161207443) (lf 139646432993296) (lf 1153051260938453072) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1008923970718318608) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832836805) (lf 9371909865326282195008) (lf 14832836805) (lf 14832836805)) (node (lf 69826975031351) (lf 972855594232954892) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1368227) (lf 963864889196724268) (lf 1368227) (lf 1368227)) (node (lf 1564843) (lf 8265105201110486532124) (lf 1564843) (lf 1564843)) (node (lf 1810637) (lf 140754333843470) (lf 1810637) (lf 1810637)) (node (lf 3195139) (lf 9076626824669780443150) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 972885282657959972) (lf 1409392645)) (node (lf 1044936279962452104) (lf 1144019866924638272) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8412634141899923931268) (lf 7379562415175108132908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 1130531063778312272) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740152582155) (lf 3473785) (lf 9076861034940148318264) (lf 24740152582155)) (node (lf 1466419) (lf 783720896249823248) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 8265006135112823734324) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718383) (lf 8781388844198808289288) (lf 17114718383) (lf 17114718383))) (node (node (lf 3691175943) (lf 900805692213452828) (lf 3691175943) (lf 3691175943)) (node (lf 9076653869361651925142) (lf 6420241642551826022428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 9371954907919625748556) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913337) (lf 8781388846397831544844) (lf 7986913337) (lf 7986913337))) (node (node (lf 99517413499013) (lf 900827139535339566) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107741) (lf 6715398561528040243240) (lf 8389107741) (lf 8389107741)) (node (lf 123709890961617) (lf 1130494776001740822) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178765) (lf 7231862348601457147924) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3211601) (lf 8707800041680603316260) (lf 13221798021)) (node (lf 7315234853) (lf 963882483530252364) (lf 7315234853) (lf 7315234853)) (node (lf 57729259970569) (lf 9298122878036193493036) (lf 57729259970569) (lf 57729259970569)) (node (lf 1049465172316979368) (lf 140754334580840) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918820095354028164) (lf 3506559) (lf 1044953873959944260) (lf 918820095354028164)) (node (lf 93091568025198314593337380) (lf 1008901980485435408) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 9372080995515052818484) (lf 1712209) (lf 1712209)) (node (lf 140753327947984) (lf 7674728314962298044424) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 1261038683465875464) (lf 1144021518205829148) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 3825639465) (lf 8264925057125391384604) (lf 3825639465) (lf 3825639465)) (node (lf 15101272279) (lf 1130531058946473992) (lf 15101272279) (lf 15101272279)) (node (lf 14020088513050138345532) (lf 972891878117212172) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100617059377319) (lf 878307492533633076) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228309039) (lf 7379517376979811090472) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 1130531060825522212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522841) (lf 8560226080294565445652) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134610055) (lf 3408225) (lf 7674674288259443916838) (lf 10134610055)) (node (lf 1062952877763625100) (lf 1135030262339436640) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044949476249731208) (lf 8264961095818015064110) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13429720636300764741676) (lf 630578719320277000) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1433743) (lf 105564055535632) (lf 135254426697798) (lf 1433743)) (node (lf 134702859460757) (lf 1144014369366392848) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027432137) (lf 9298122883533751631926) (lf 14027432137) (lf 14027432137)) (node (lf 16980549875) (lf 9002947931467330224136) (lf 16980549875) (lf 16980549875))) (node (node (lf 12684861581) (lf 1134999476013858856) (lf 12684861581) (lf 12684861581)) (node (lf 499763) (lf 9371765730346996776988) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 1130531059214909452) (lf 1810635) (lf 1810635)) (node (lf 1153061709118619886) (lf 1153002877996924942) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 57727112241189) (lf 864791194952532022) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575609) (lf 7896125290236420390952) (lf 12953575609) (lf 12953575609)) (node (lf 8929278100447367282850) (lf 140754334040102) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 7674674279463350894614) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 7674593222366639472676) (lf 1597575)) (node (lf 101716168335497) (lf 918839882200670272) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681079912863791333380) (lf 7527082324569524437036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 140750642700356) (lf 16443547813) (lf 16443547813))) (node (node (lf 109962438189188) (lf 3309933) (lf 118759604404280) (lf 109962438189188)) (node (lf 4362461229) (lf 1144000075715018768) (lf 4362461229) (lf 4362461229)) (node (lf 100344827885064449117683724) (lf 9371909855430677545006) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718443) (lf 6051207670890045292552) (lf 17114718443) (lf 17114718443))) (node (node (lf 1946329093) (lf 774708756574732316) (lf 1108013066178445416) (lf 1946329093)) (node (lf 135802102669491) (lf 1144037459110920208) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564237461) (lf 7896125307828606435400) (lf 14564237461) (lf 14564237461)) (node (lf 135805995245751) (lf 6789068428839538032652) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 29140078370853) (lf 1008913530458210348) (lf 29140078370853) (lf 29140078370853)) (node (lf 2056363) (lf 9371954881531346681884) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 1130494775867523092) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 140747018387470) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 9076680879959936892964) (lf 4630683653)) (node (lf 7181033515) (lf 918844288233209928) (lf 7181033515) (lf 7181033515)) (node (lf 12027736542807803314182) (lf 9298023798844391161900) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577847527) (lf 1130538760359821392) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217707533) (lf 3219847) (lf 1153056756886061112) (lf 42334217707533)) (node (lf 12148170899) (lf 900814488306286608) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 8265042163909842763828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248936169) (lf 7674593206973476683784) (lf 17248936169) (lf 17248936169))) (node (node (lf 12282159251) (lf 918841536836894748) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 7379472334386467536924) (lf 1515577) (lf 1515577)) (node (lf 12618104419007622332438) (lf 9372081014206750490710) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 206716105719864) (lf 972868788372684812) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 8412526040113757855906) (lf 1008901980485607470) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16980123837) (lf 7895990182247599030312) (lf 16980123837) (lf 16980123837)) (node (lf 141302345441489) (lf 1130517865746268182) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162383) (lf 9002749779680795328532) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543577607) (lf 3359063) (lf 1153035864822644772) (lf 1543577607)) (node (lf 95119232770189) (lf 1135019267223158860) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013061) (lf 9372080991117006307372) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726091) (lf 140754334613612) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828892453707908) (lf 85766403489808) (lf 9076861041537218084932) (lf 918828892453707908)) (node (lf 101716973740181) (lf 900818886352863248) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750363153) (lf 8265006136212335362102) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662547) (lf 936823494653034504) (lf 16443662547) (lf 16443662547))) (node (node (lf 153935386148872) (lf 810740302842593320) (lf 153935386148872) (lf 153935386148872)) (node (lf 532537) (lf 7379508363183486566428) (lf 532537) (lf 532537)) (node (lf 123159866687688) (lf 1130538755527983112) (lf 123159866687688) (lf 123159866687688)) (node (lf 9445872513900345131228) (lf 1153035863212032012) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 127005875314855) (lf 963869287243235380) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575599) (lf 9371765736944066543656) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 1130538757407031332) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 9076861015148939018260) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3514795) (lf 7674728331454972461094) (lf 1122313)) (node (lf 7449468967) (lf 1144037459110920259) (lf 7449468967) (lf 7449468967)) (node (lf 1663051) (lf 7527136368864564609070) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 9002641686692668473352) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361898505) (lf 112161125400592) (lf 1108015258624950342) (lf 44531361898505)) (node (lf 9002857885867424759956) (lf 1008911876090232848) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12470512451469747699730) (lf 9372080996614564446262) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104664461493) (lf 1062968268442927112) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237135) (lf 783720904101576748) (lf 1237135) (lf 1237135)) (node (lf 516139) (lf 8265006121918684200988) (lf 516139) (lf 516139)) (node (lf 2056395) (lf 1130538755796418572) (lf 2056395) (lf 2056395)) (node (lf 17249067261) (lf 7231862345302922264590) (lf 17249067261) (lf 17249067261))) (node (node (lf 31338833174537) (lf 918834390481076278) (lf 31338833174537) (lf 31338833174537)) (node (lf 141300197728441) (lf 8265105207707556298792) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258181) (lf 138003206307896) (lf 7047258181) (lf 7047258181)) (node (lf 3211569) (lf 936831191234428950) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90117) (lf 3424565) (lf 1153035863883120662) (lf 90117)) (node (lf 7046766629) (lf 1008913531129298998) (lf 7046766629) (lf 7046766629)) (node (lf 565315) (lf 6641611587432091074604) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1130538758749208632) (lf 7852564549) (lf 7852564549))) (node (node (lf 4899086345) (lf 3309923) (lf 140751985229862) (lf 4899086345)) (node (lf 131403384971431) (lf 756690501989793808) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980235) (lf 7527172397661583638574) (lf 13758980235) (lf 13758980235)) (node (lf 16980484269) (lf 7674485120582419595272) (lf 16980484269) (lf 16980484269))) (node (node (lf 5435957257) (lf 117653516083216) (lf 1062968273274765392) (lf 5435957257)) (node (lf 31339772698647) (lf 1008916274136809488) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 9371846814931498893376) (lf 14430134419) (lf 14430134419)) (node (lf 8523800691) (lf 9076861008551869251592) (lf 8523800691) (lf 8523800691))) (node (node (lf 1843357) (lf 864785697394393132) (lf 1843357) (lf 1843357)) (node (lf 1007667) (lf 8265042150715703230492) (lf 1007667) (lf 1007667)) (node (lf 6510321693) (lf 137998239318030) (lf 6510321693) (lf 6510321693)) (node (lf 17249050849) (lf 8707601871202370748430) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597587) (lf 3473729) (lf 828752496087728164) (lf 1597587)) (node (lf 128104447385737) (lf 1008911880586788928) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713432342661) (lf 7084369473998944649260) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986815079) (lf 138004279394374) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624254603) (lf 3482023) (lf 8560226100085774745656) (lf 13624254603)) (node (lf 4362444841) (lf 864783491727163408) (lf 4362444841) (lf 4362444841)) (node (lf 130305886871749) (lf 7379517383576880857140) (lf 130305886871749) (lf 130305886871749)) (node (lf 2089199) (lf 1153003977105915912) (lf 2089199) (lf 2089199))) (node (node (lf 99516339626117) (lf 878300893853155356) (lf 9076861061328427384936) (lf 99516339626117)) (node (lf 100617327796375) (lf 7084306414808068325404) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269854691524) (lf 9371909869724328706120) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1144050111280365782) (lf 6125057699778824273932) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 88255274414891845003001860) (lf 1144021519279570988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575901) (lf 7084324435803647606824) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 138003206012948) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 140751985033230) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3457353) (lf 1062939679261245476) (lf 11074084997)) (node (lf 15772016811) (lf 1135017065582231619) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 9298059827641410191404) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047028777) (lf 138005085618292) (lf 7047028777) (lf 7047028777))) (node (node (lf 112710479093899) (lf 3473789) (lf 972891881875308612) (lf 112710479093899)) (node (lf 1482805) (lf 1144008871808172048) (lf 1482805) (lf 1482805)) (node (lf 16040730767) (lf 9298077846437966217268) (lf 16040730767) (lf 16040730767)) (node (lf 17248919761) (lf 828737102924939272) (lf 17248919761) (lf 17248919761))) (node (node (lf 14429905047) (lf 1008892084880957468) (lf 14429905047) (lf 14429905047)) (node (lf 4362543159) (lf 9371720694350722990108) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415255) (lf 1130493675550572552) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089211) (lf 9076626823570268815372) (lf 2089211) (lf 2089211))) (node (node (lf 30239724216359) (lf 1144009973803499566) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091053) (lf 7084360464600666636328) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 140754333909014) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 1153022669609173012) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764852231) (lf 3539287) (lf 1108004266595762212) (lf 4764852231)) (node (lf 130303739076749) (lf 1008923975214694486) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 7896017207143898185774) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 140754334679156) (lf 1941613) (lf 1941613))) (node (node (lf 1215997189231337482) (lf 95668450738192) (lf 1044949469739221062) (lf 1215997189231337482)) (node (lf 103916265447589) (lf 1144013269854748688) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027432137) (lf 9298059833138968330294) (lf 14027432137) (lf 14027432137)) (node (lf 9224480056519836713138) (lf 1098953083654291464) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478020865789331144716) (lf 900812295390167080) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288703145) (lf 9371756723147742019612) (lf 106115288703145) (lf 106115288703145)) (node (lf 761883) (lf 1130493675819008012) (lf 761883) (lf 761883)) (node (lf 2089087) (lf 1108004264985149452) (lf 2089087) (lf 2089087))) (node (node (lf 8486285992611741450374) (lf 1008913530995081268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325175) (lf 9298023796645367906344) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 1130517866820010022) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 7674584207470803320854) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 9076861016248450646038) (lf 1138821)) (node (lf 3825541129) (lf 1144014371850010678) (lf 3825541129) (lf 3825541129)) (node (lf 1614019) (lf 7527055302971760164908) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 138003206406212) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261111943) (lf 3228009) (lf 882806686732550200) (lf 110512261111943)) (node (lf 855780147877691534) (lf 819740897712504848) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928551710733) (lf 9371846805035894243374) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298226494919463764140) (lf 6051198663690790535176) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10134659219) (lf 138546787147792) (lf 9003056057440805912656) (lf 10134659219)) (node (lf 65424633159703) (lf 1008918473160097808) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443400389) (lf 9371864829330008408128) (lf 16443400389) (lf 16443400389)) (node (lf 7986667575) (lf 6051171644292049518604) (lf 7986667575) (lf 7986667575))) (node (node (lf 303139) (lf 900827139401121836) (lf 303139) (lf 303139)) (node (lf 1548459) (lf 8265060165114212745244) (lf 1548459) (lf 1548459)) (node (lf 1843421) (lf 1130534357884059662) (lf 1843421) (lf 1843421)) (node (lf 1157564759124213952) (lf 7674593210272011567118) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 9076626836764408348708) (lf 1409359877)) (node (lf 1044928033423917192) (lf 1135012667535679552) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15369609413) (lf 8264961094718503436332) (lf 15369609413) (lf 15369609413)) (node (lf 7449927719) (lf 138005219033158) (lf 7449927719) (lf 7449927719))) (node (node (lf 909820592747806859) (lf 3408249) (lf 140751985377336) (lf 909820592747806859)) (node (lf 1369129474180087848) (lf 1008898681950502928) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 114912724033677) (lf 7379562419573154644020) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 7674584199774221926408) (lf 17114718439) (lf 17114718439))) (node (node (lf 810733704834072708) (lf 864780749122306076) (lf 1153056760375722092) (lf 810733704834072708)) (node (lf 135801968320663) (lf 8264898035527627112476) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269451923604) (lf 9298122895628379537484) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1144050110474928310) (lf 7674584201973245181964) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 99517145063557) (lf 864786796906020910) (lf 99517145063557) (lf 99517145063557)) (node (lf 8389107765) (lf 8264916056523206393896) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 1130537656821645332) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293449) (lf 7674521155976508391444) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3440973) (lf 140748494782500) (lf 13221601413)) (node (lf 7315234859) (lf 1144024269602144328) (lf 7315234859) (lf 7315234859)) (node (lf 57729259986953) (lf 9298077842039919706156) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 1130534363923857512) (lf 15638241481) (lf 15638241481))) (node (node (lf 112711552835717) (lf 3383707) (lf 9002947964452679057476) (lf 112711552835717)) (node (lf 64325255864341) (lf 900815587817930768) (lf 64325255864341) (lf 64325255864341)) (node (lf 130855844003982) (lf 9371909858729212428340) (lf 130855844003982) (lf 130855844003982)) (node (lf 130857723298000) (lf 9076626821371245559816) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 3825393685) (lf 1135014318951071772) (lf 3825393685) (lf 3825393685)) (node (lf 4362543157) (lf 7379481341585722294300) (lf 4362543157) (lf 4362543157)) (node (lf 1108004270019068054) (lf 137997836664840) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14020088513050675347548) (lf 936825693676290060) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88859811084653856798556166) (lf 819754092724666420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592311) (lf 9297969753449839362088) (lf 4362592311) (lf 4362592311)) (node (lf 876647) (lf 137999715713060) (lf 876647) (lf 876647)) (node (lf 3408153) (lf 936830091722801172) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 1153049058962374692) (lf 9597689991)) (node (lf 1062944631225090188) (lf 1135024766928781398) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906121) (lf 7379517380278345973806) (lf 128107668906121) (lf 128107668906121)) (node (lf 59930162339885) (lf 6051162634893771505672) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 11745222795) (lf 107214463729680) (lf 140751447654470) (lf 11745222795)) (node (lf 134702591025317) (lf 963870381587218448) (lf 134702591025317) (lf 134702591025317)) (node (lf 1712329) (lf 9298077847537477845046) (lf 1712329) (lf 1712329)) (node (lf 8389566565) (lf 8560226073697495678984) (lf 8389566565) (lf 8389566565))) (node (node (lf 85837127663780156267462668) (lf 1008898686447255592) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105565532897448) (lf 7896026204447548293148) (lf 105565532897448) (lf 105565532897448)) (node (lf 614427) (lf 137998105100300) (lf 614427) (lf 614427)) (node (lf 14093884496544365527102) (lf 1153056753933271052) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2751782949) (lf 1144013269854871604) (lf 2751782949) (lf 2751782949)) (node (lf 1581121) (lf 8265042157312772997160) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1130534359494672422) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 1153012774138593302) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 6789149506826970382372) (lf 1138823)) (node (lf 101716168335525) (lf 900825483422752832) (lf 101716168335525) (lf 101716168335525)) (node (lf 42336097181701) (lf 9371729710346070769708) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906676933) (lf 1130537660042870852) (lf 15906676933) (lf 15906676933))) (node (node (lf 900812293645844612) (lf 3178861) (lf 9076680890955053170744) (lf 900812293645844612)) (node (lf 1071961176664227982) (lf 963856087935844368) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928551661581) (lf 9371864819434403758126) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584176538450182190) (lf 7674512142180183867400) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 945853788350218387) (lf 139651063988240) (lf 1153055658985029712) (lf 945853788350218387)) (node (lf 93696104703966975552176150) (lf 1135024762163740688) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16443482329) (lf 9298167925027583557696) (lf 16443482329) (lf 16443482329)) (node (lf 113039213249465437307715638) (lf 9076437672385918910476) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1400995) (lf 1008900880973791267) (lf 1400995) (lf 1400995)) (node (lf 2056383) (lf 9298122869240100470812) (lf 2056383) (lf 2056383)) (node (lf 2072797) (lf 1130485979774369812) (lf 2072797) (lf 2072797)) (node (lf 3219847) (lf 1153022669206519822) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 8560172045895129923620) (lf 2483134469)) (node (lf 1400875) (lf 1144021520621748288) (lf 1400875) (lf 1400875)) (node (lf 56630687899719) (lf 7527136367765052981292) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040927463) (lf 1130533262801600592) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217674763) (lf 3506553) (lf 9076870042139403075640) (lf 42334217674763)) (node (lf 3691421747) (lf 810742494416699408) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 9298023803242437673012) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960233) (lf 1153011673687425032) (lf 16040960233) (lf 16040960233))) (node (node (lf 5838659591) (lf 900827138327379996) (lf 5838659591) (lf 5838659591)) (node (lf 9076626847213796245654) (lf 6641602571436743295004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672326) (lf 9372081008709192351820) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986815033) (lf 9076536751577721241612) (lf 7986815033) (lf 7986815033))) (node (node (lf 125906229502117) (lf 918829992434565166) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559221) (lf 7084333443002902364200) (lf 12953559221) (lf 12953559221)) (node (lf 15101305049) (lf 1130504671606538262) (lf 15101305049) (lf 15101305049)) (node (lf 3195149) (lf 738671707447132180) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 8781587017975575740452) (lf 7231862348606289805445)) (node (lf 7315234829) (lf 1008918477656555596) (lf 7315234829) (lf 7315234829)) (node (lf 57729796874249) (lf 9371909854331165917228) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 1130534364192292972) (lf 1925227) (lf 1925227))) (node (node (lf 918828891447050372) (lf 3539327) (lf 1062968272469459012) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 1135002771930857488) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395977) (lf 7379562420672666271798) (lf 53331750395977) (lf 53331750395977)) (node (lf 1990771) (lf 972885280778911752) (lf 1990771) (lf 1990771))) (node (node (lf 153933104447496) (lf 774711505823563816) (lf 153933104447496) (lf 153933104447496)) (node (lf 466997) (lf 9297942725255005323292) (lf 466997) (lf 466997)) (node (lf 14564384969) (lf 1130533257969762312) (lf 14564384969) (lf 14564384969)) (node (lf 114852565098911132447113276) (lf 8560226075896518934540) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 96218610196615) (lf 918833290969448500) (lf 96218610196615) (lf 96218610196615)) (node (lf 8523341879) (lf 7527091329569755938856) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 1130533259848810532) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 1153035863748902932) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 8560118003799113007142) (lf 11208351879)) (node (lf 1433647) (lf 1135030259721961539) (lf 1433647) (lf 1433647)) (node (lf 1044953874296242312) (lf 9297978763947629002798) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16980484331) (lf 7674476113383164837896) (lf 16980484331) (lf 16980484331))) (node (node (lf 1140973581) (lf 105557613084688) (lf 17181638726) (lf 1140973581)) (node (lf 134702322458773) (lf 900825483422728208) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206733) (lf 9371909859828724056118) (lf 15101206733) (lf 15101206733)) (node (lf 139104664576181) (lf 9076734907762302648328) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14832345229) (lf 1135014319756378152) (lf 14832345229) (lf 14832345229)) (node (lf 499739) (lf 7379562406379015110684) (lf 499739) (lf 499739)) (node (lf 2056413) (lf 1130533258238197772) (lf 2056413) (lf 2056413)) (node (lf 1153061709118619838) (lf 6051207674188580175886) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 3825541159) (lf 864791188510081078) (lf 3825541159) (lf 3825541159)) (node (lf 141300197744825) (lf 8265060171711282511912) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 1130511270958104632) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 9076626829067826954262) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 972868789983297572) (lf 1204363)) (node (lf 128105521160359) (lf 918841539252813888) (lf 128105521160359) (lf 128105521160359)) (node (lf 11953940559313576148996) (lf 7896017206044386557996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369543845) (lf 140754334285892) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 3162479) (lf 1044936275599605816) (lf 1006739467)) (node (lf 3154485265) (lf 774711497837576208) (lf 3154485265) (lf 3154485265)) (node (lf 100344827939109294114947084) (lf 9298167915131978907694) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958123) (lf 6124994647185017716744) (lf 1958123) (lf 1958123))) (node (node (lf 3557007381) (lf 878296495806578716) (lf 140753059381352) (lf 3557007381)) (node (lf 105015777091751) (lf 1144052852273938448) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443449493) (lf 8265060189303468556360) (lf 16443449493) (lf 16443449493)) (node (lf 140204310323415) (lf 972858892767887372) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 29140078338053) (lf 1135001675037114412) (lf 29140078338053) (lf 29140078338053)) (node (lf 1126004373065187498) (lf 9372080982320913285148) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16980353181) (lf 1130504671472320532) (lf 16980353181) (lf 16980353181)) (node (lf 3416479) (lf 972891878251429902) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 1153029267752779812) (lf 4630814725)) (node (lf 11745468587) (lf 963880277192015939) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821732469624815622) (lf 9371810775139363586092) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 140754334384208) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217805837) (lf 3375485) (lf 936856480001867844) (lf 42334217805837)) (node (lf 16308936883) (lf 918828887084204048) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 9298059832039456702516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040927441) (lf 972868788104249352) (lf 16040927441) (lf 16040927441))) (node (node (lf 14429642899) (lf 963859940924637212) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558581) (lf 7527046286976412385308) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856248573974) (lf 9372081019704308629600) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 206715971502136) (lf 1153012773467504652) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 8412490009117514285188) (lf 1008913530592428078) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685058221) (lf 8264925063722461151272) (lf 12685058221) (lf 12685058221)) (node (lf 15101272273) (lf 1130531059885998102) (lf 15101272273) (lf 15101272273)) (node (lf 3211535) (lf 9002758786880050085908) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617319431) (lf 3408215) (lf 1044953871812460580) (lf 2617319431)) (node (lf 130303739125925) (lf 1135019264605519939) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035269) (lf 6715425586424339398702) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 1130537662861443182) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 107212852920336) (lf 1153051260133146692) (lf 1171471)) (node (lf 134702591025331) (lf 918833285130780688) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396644407632368042000) (lf 9298023804341949300790) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16443662515) (lf 118756383178760) (lf 16443662515) (lf 16443662515))) (node (node (lf 237595) (lf 819747502097350696) (lf 237595) (lf 237595)) (node (lf 466985) (lf 7527082315773431414812) (lf 466985) (lf 466985)) (node (lf 778333) (lf 140754333794312) (lf 778333) (lf 778333)) (node (lf 9445872513900345131196) (lf 1044953870201847820) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100617059360903) (lf 963869282075697204) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581247) (lf 7379562412976084877352) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 140754334023716) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 1153055654958497812) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1140924423) (lf 3539297) (lf 1153029267886997542) (lf 1140924423)) (node (lf 7449468943) (lf 1144037463741677664) (lf 7449468943) (lf 7449468943)) (node (lf 7181279307) (lf 7896071250339426730030) (lf 7181279307) (lf 7181279307)) (node (lf 16980484325) (lf 9076428662987640897544) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957263) (lf 112155286855696) (lf 140753326932038) (lf 5435957263)) (node (lf 9002839869819446395028) (lf 1135012667535654928) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761491) (lf 7527172407557188288576) (lf 1761491) (lf 1761491)) (node (lf 16980549813) (lf 1071975467697684488) (lf 16980549813) (lf 16980549813))) (node (node (lf 1564823) (lf 810742501865848876) (lf 1564823) (lf 1564823)) (node (lf 516123) (lf 9298023790048298139676) (lf 516123) (lf 516123)) (node (lf 137453719142602) (lf 140754333827084) (lf 137453719142602) (lf 137453719142602)) (node (lf 141304359002337) (lf 738668408912248846) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 57728185999399) (lf 918834384642531382) (lf 57728185999399) (lf 57728185999399)) (node (lf 17248559293) (lf 9371909852132142661672) (lf 17248559293) (lf 17248559293)) (node (lf 7047258149) (lf 1130531062167699512) (lf 7047258149) (lf 7047258149)) (node (lf 3244337) (lf 1044917583901933590) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90119) (lf 3506485) (lf 1108004265656238102) (lf 90119)) (node (lf 31338833158153) (lf 1135007172595253302) (lf 31338833158153) (lf 31338833158153)) (node (lf 581699) (lf 6715398563727063498796) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 140754334187576) (lf 7852564517) (lf 7852564517))) (node (node (lf 40134926016521) (lf 3342691) (lf 1153049059096592422) (lf 40134926016521)) (node (lf 131403384971407) (lf 774704900767711248) (lf 131403384971407) (lf 131403384971407)) (node (lf 1925323) (lf 7896107279136445759534) (lf 1925323) (lf 1925323)) (node (lf 15906480301) (lf 972855593964519432) (lf 15906480301) (lf 15906480301))) (node (node (lf 10035389073414974177288) (lf 123151745310736) (lf 1098997070293794896) (lf 10035389073414974177288)) (node (lf 65424767508519) (lf 1135017065582231568) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564352197) (lf 7896125303430559924288) (lf 14564352197) (lf 14564352197)) (node (lf 8523800679) (lf 1153051256106614792) (lf 8523800679) (lf 8523800679))) (node (node (lf 1843393) (lf 864785690951942188) (lf 1843393) (lf 1843393)) (node (lf 94905178124558540946620442) (lf 9298059818845317169180) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 1130517865209397262) (lf 8389369933) (lf 8389369933)) (node (lf 17249050817) (lf 9002749776382260445198) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 7674674287159932289060) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 1008911876090257472) (lf 128105521160329) (lf 128105521160329)) (node (lf 15369576645) (lf 7379517379178834346028) (lf 15369576645) (lf 15369576645)) (node (lf 7047274567) (lf 138004547862598) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 3252619) (lf 9076734934150581715000) (lf 11476787339)) (node (lf 3020234769) (lf 900812289282998288) (lf 3020234769) (lf 3020234769)) (node (lf 112713566560397) (lf 7527091336166825705524) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718383) (lf 6125057697579801018376) (lf 17114718383) (lf 17114718383))) (node (node (lf 10537312389) (lf 819744752848519196) (lf 1153055660595642472) (lf 10537312389)) (node (lf 135801968418983) (lf 7379454319987958022172) (lf 135801968418983) (lf 135801968418983)) (node (lf 990910679371776148) (lf 9298167929425630068808) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1144050111280365750) (lf 6789140486433576091660) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 99517413531813) (lf 878300895061114926) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389140541) (lf 7379472340983537303592) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348688) (lf 1130531059751780372) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3383707) (lf 1153049057485979662) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221568645) (lf 3490121) (lf 1071946878650204196) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 1135017070347386952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 9371846803936382615596) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282128667113555558440) (lf 138005219836022) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112711552835723) (lf 3506557) (lf 8560226106682844512324) (lf 112711552835723)) (node (lf 64324987412517) (lf 810743593928343568) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040681615) (lf 9371864822732938641460) (lf 16040681615) (lf 16040681615)) (node (lf 17248886993) (lf 7674674271766769500168) (lf 17248886993) (lf 17248886993))) (node (node (lf 118209782145159) (lf 1008913529384468508) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655849) (lf 6641611578635998052380) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164759) (lf 1130494775062216712) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056435) (lf 1153022669072302092) (lf 2056435) (lf 2056435))) (node (node (lf 30239724199943) (lf 1144009971319988270) (lf 30239724199943) (lf 30239724199943)) (node (lf 16980091037) (lf 7379508369780556333096) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 1130494776941264932) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 7674728321559367811092) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617434119) (lf 3359067) (lf 140751985213476) (lf 2617434119)) (node (lf 130304812884109) (lf 1008923970718318659) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107668971721) (lf 8264952088618760306734) (lf 128107668971721) (lf 128107668971721)) (node (lf 68726792478797) (lf 140754334695542) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1215997189231337478) (lf 107214061027344) (lf 1062963868517138502) (lf 1215997189231337478)) (node (lf 103916265447573) (lf 864791188308672528) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206733) (lf 9371846809433940754486) (lf 15101206733) (lf 15101206733)) (node (lf 2007157) (lf 1107960283043250184) (lf 2007157) (lf 2007157))) (node (node (lf 10478164980977407000588) (lf 900827139132686376) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864792845495992488) (lf 7084369465202851627036) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778323) (lf 1130494775330652172) (lf 778323) (lf 778323)) (node (lf 14093884496544902529118) (lf 140751985016844) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8486322021408760414342) (lf 1135006073083625524) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564847) (lf 9371810772940340330536) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 138003206160422) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 972867689532129302) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 1153052356557783062) (lf 1204357)) (node (lf 7046897705) (lf 1144014369366499382) (lf 7046897705) (lf 7046897705)) (node (lf 1663171) (lf 7895990184446622285868) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1130531062973005892) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261111941) (lf 3260777) (lf 7674728341350577111096) (lf 110512261111941)) (node (lf 1071961176664260774) (lf 864776894657298448) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928820162629) (lf 7896125293534955274286) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 6124985639985762959368) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 138551552344080) (lf 1153049061915164752) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 1135019264605519888) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14161584277) (lf 8265105220901695832128) (lf 14161584277) (lf 14161584277)) (node (lf 69826975260759) (lf 6789041407241773760524) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 319523) (lf 918828892922937388) (lf 319523) (lf 319523)) (node (lf 2056381) (lf 9298077833243826683932) (lf 2056381) (lf 2056381)) (node (lf 15101305037) (lf 1130537656418992142) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 1153012773601722382) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 882795691616272420) (lf 2483101701)) (node (lf 8560118005452542083208) (lf 1135014321366990912) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13758931077) (lf 9297978762848117375020) (lf 13758931077) (lf 13758931077)) (node (lf 7986798663) (lf 17181925446) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 3424633) (lf 9076843020541638803512) (lf 1155085)) (node (lf 1369119578441187344) (lf 1134999473395925008) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 130306155323533) (lf 7527136372163099492404) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773452463) (lf 972867688592605192) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 864776894858919964) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 9297915703657241051164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269854576788) (lf 9371909871923351961676) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 9372058511608756486326) (lf 972867688861040652) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125906229469349) (lf 864786790463569966) (lf 125906229469349) (lf 125906229469349)) (node (lf 4094009373) (lf 9297933724652820332584) (lf 4094009373) (lf 4094009373)) (node (lf 193520556818512) (lf 1130538756333289492) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326217) (lf 1153003977911222292) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 972891879727824932) (lf 11074183301)) (node (lf 59926403964941) (lf 963882481382768716) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874309) (lf 9371864818334892130348) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241449) (lf 1130537662458789992) (lf 15638241449) (lf 15638241449))) (node (node (lf 112711552966797) (lf 3408255) (lf 9076734940747651481668) (lf 112711552966797)) (node (lf 64324987297813) (lf 918829986595848208) (lf 64324987297813) (lf 64324987297813)) (node (lf 15973613710) (lf 9298167918430513791028) (lf 15973613710) (lf 15973613710)) (node (lf 140753462198480) (lf 1153022668803866632) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 3825393673) (lf 1144003926019784732) (lf 3825393673) (lf 3825393673)) (node (lf 4362543157) (lf 7527055294175667142684) (lf 4362543157) (lf 4362543157)) (node (lf 135254427492502) (lf 1130517864806744072) (lf 135254427492502) (lf 135254427492502)) (node (lf 14020088513050675347516) (lf 118756651614220) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88859811120682653817520134) (lf 864790095440904244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592303) (lf 9371756729744811786280) (lf 4362592303) (lf 4362592303)) (node (lf 843843) (lf 1130517866685792292) (lf 843843) (lf 843843)) (node (lf 3424537) (lf 1044916484390305812) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 9076861023945032040484) (lf 10134560903)) (node (lf 1062952877763674252) (lf 1144031961552699459) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044953874766045380) (lf 7527091332868290822190) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 68726792233005) (lf 6789032397843495747592) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222791) (lf 100060054863888) (lf 127557845188678) (lf 11745222791)) (node (lf 134702591025301) (lf 1008906378532012048) (lf 134702591025301) (lf 134702591025301)) (node (lf 1843409) (lf 9371864823832450269238) (lf 1843409) (lf 1843409)) (node (lf 8389566517) (lf 8707800026287440527368) (lf 8389566517) (lf 8389566517))) (node (node (lf 10537312397) (lf 1008898681950724136) (lf 10537312397) (lf 10537312397)) (node (lf 105565532881064) (lf 8264961085922410414108) (lf 105565532881064) (lf 105565532881064)) (node (lf 104576584825608356753915930) (lf 1130517865075179532) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457101795695841518534718) (lf 6051198666989325418510) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 31338833174565) (lf 1144021519816441908) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362575929) (lf 9298059825442386935848) (lf 4362575929) (lf 4362575929)) (node (lf 1990819) (lf 1130537658029604902) (lf 1990819) (lf 1990819)) (node (lf 3227943) (lf 7231952421693516349462) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 7231871364596804927524) (lf 1204359)) (node (lf 92919941079177) (lf 900827140743299136) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940561512800755778) (lf 7084360466799689891884) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906676901) (lf 1130538759554515012) (lf 15906676901) (lf 15906676901))) (node (node (lf 900812293645844612) (lf 3195245) (lf 1153029269094957112) (lf 900812293645844612)) (node (lf 8781505959233624260750) (lf 1008892084880637968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 8265105211006091182126) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1648378493627318318) (lf 8559955857719852957704) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1220629) (lf 756694358065217564) (lf 1153056758496673872) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 1144031961552699408) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832836757) (lf 9371954901322555981888) (lf 14832836757) (lf 14832836757)) (node (lf 140204310421719) (lf 1152999579327774732) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1466531) (lf 1008900885470511148) (lf 1466531) (lf 1466531)) (node (lf 1466539) (lf 9371909845535072895004) (lf 1466539) (lf 1466539)) (node (lf 1810589) (lf 738671711003901972) (lf 1810589) (lf 1810589)) (node (lf 3293443) (lf 1153029266276384782) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 8781532974780047196196) (lf 4630618117)) (node (lf 3154485291) (lf 918844280247222307) (lf 3154485291) (lf 3154485291)) (node (lf 47833655336967) (lf 7896071249239915102252) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577798375) (lf 1130534362313244752) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957921293) (lf 3539321) (lf 1153052358839484472) (lf 24740957921293)) (node (lf 3691405331) (lf 819749693805658128) (lf 3691405331) (lf 3691405331)) (node (lf 8707854109071898132676) (lf 9371810779537410097204) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248936173) (lf 6789149491433807593480) (lf 17248936173) (lf 17248936173))) (node (node (lf 5838921751) (lf 918823944650850332) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 6715389547731715719196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12617996332616565440534) (lf 9298167937122211463254) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7852597305) (lf 1153011673955860492) (lf 7852597305) (lf 7852597305))) (node (node (lf 125906229436549) (lf 918841538044854318) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953559213) (lf 7379481348182792060968) (lf 12953559213) (lf 12953559213)) (node (lf 15101305041) (lf 1130511268676403222) (lf 15101305041) (lf 15101305041)) (node (lf 3244301) (lf 7674584206371291693076) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3162451) (lf 9002947946860493013028) (lf 1105927)) (node (lf 59926403915789) (lf 1008918473160097859) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101424440460528091144) (lf 9298167914032467279916) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7449976939) (lf 1130537662727225452) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828892453707914) (lf 112163272884259) (lf 140751985475652) (lf 918828892453707914)) (node (lf 93091568025198314593222676) (lf 1144009971319816208) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 44535388905489) (lf 7527136373262611120182) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986913395) (lf 8560172030501967134728) (lf 7986913395) (lf 7986913395))) (node (node (lf 153935386165268) (lf 878296496611885096) (lf 153935386165268) (lf 153935386165268)) (node (lf 4362543145) (lf 9371729701549977747484) (lf 4362543145) (lf 4362543145)) (node (lf 123709622509769) (lf 1130534357481406472) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224719085) (lf 8707800028486463782924) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 127005338443943) (lf 918833285130903604) (lf 127005338443943) (lf 127005338443943)) (node (lf 8523341871) (lf 7896026211044618059816) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 1130534359360454692) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 140751985082388) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 9076626837863919976486) (lf 11208417415)) (node (lf 3154468903) (lf 1135030264486920288) (lf 3154468903) (lf 3154468903)) (node (lf 1044953874766045320) (lf 9371765740242601426990) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15906726093) (lf 972854494452875272) (lf 15906726093) (lf 15906726093))) (node (node (lf 44531361898509) (lf 107215269134352) (lf 1099005860212703302) (lf 44531361898509)) (node (lf 6936804533563976614036) (lf 918839882200645648) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206729) (lf 9298167919530025418806) (lf 15101206729) (lf 15101206729)) (node (lf 16443662517) (lf 1153035862943596552) (lf 16443662517) (lf 16443662517))) (node (node (lf 121506572181645) (lf 1144006675268616232) (lf 121506572181645) (lf 121506572181645)) (node (lf 1007677) (lf 7527136358968959959068) (lf 1007677) (lf 1007677)) (node (lf 1728715) (lf 1130534357749841932) (lf 1728715) (lf 1728715)) (node (lf 1153061709118554302) (lf 6125057700878335901710) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 2751782921) (lf 878307492667850806) (lf 2751782921) (lf 2751782921)) (node (lf 17248559295) (lf 9298077839840896450600) (lf 17248559295) (lf 17248559295)) (node (lf 7315726437) (lf 138001057890360) (lf 7315726437) (lf 7315726437)) (node (lf 3391789) (lf 1153022669743390742) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 8560036937906308562980) (lf 1335435)) (node (lf 128104447402121) (lf 963875884313002048) (lf 128104447402121) (lf 128104447402121)) (node (lf 11953940561512599404548) (lf 8264952087519248678956) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003074085041038983332) (lf 114354578571291) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 80396297311661228071944203) (lf 3244399) (lf 1107986671322316856) (lf 80396297311661228071944203)) (node (lf 4362461225) (lf 783718697226534928) (lf 4362461225) (lf 4362461225)) (node (lf 100344827939107644646129676) (lf 9371954891426951331886) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943791) (lf 675614715594063880) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626131) (lf 878297595318222876) (lf 1108015265201700972) (lf 99516339626131)) (node (lf 101717107859607) (lf 6346436651858344083484) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443482309) (lf 9298077857433082495048) (lf 16443482309) (lf 16443482309)) (node (lf 140204310323383) (lf 1153002877862707212) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88253503491431971867082756) (lf 1135014320024813612) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548349) (lf 6420241649148895789096) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 1130511268542185492) (lf 6510338135) (lf 6510338135)) (node (lf 3424517) (lf 8560226076996030562318) (lf 3424517) (lf 3424517)))) (node (node (node (lf 78582687194285503361908741) (lf 3293511) (lf 936838887815823396) (lf 78582687194285503361908741)) (node (lf 11611234443) (lf 963880284506996808) (lf 11611234443) (lf 11611234443)) (node (lf 12027736550504384708614) (lf 7527172396562072010796) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 138004280311912) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000833945388945089052676) (lf 3391869) (lf 118760409710660) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 963864884028997648) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 9371846808334429126708) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248936145) (lf 8560036922513145774088) (lf 17248936145) (lf 17248936145))) (node (node (lf 118209782145171) (lf 963856087936163868) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 7895981168451274506268) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038389123694614) (lf 1130480481410842632) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1024123) (lf 7674674273965792755724) (lf 1024123) (lf 1024123))) (node (node (lf 8412526037914533249156) (lf 1135002774548742190) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685058205) (lf 9297942731852075089960) (lf 12685058205) (lf 12685058205)) (node (lf 17248821465) (lf 1130534358420930582) (lf 17248821465) (lf 17248821465)) (node (lf 3244303) (lf 1153012774004375572) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 1062968270321975332) (lf 4764803079)) (node (lf 130303739125901) (lf 1135019269370642508) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455598217) (lf 7084360467899201519662) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 1130538762373087342) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961448974183116652550) (lf 92369915805712) (lf 1153052359644790852) (lf 9961448974183116652550)) (node (lf 99517816152213) (lf 963869282075574288) (lf 99517816152213) (lf 99517816152213)) (node (lf 1513254010118275088) (lf 9371810780636921724982) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16577880275) (lf 1044909887320539144) (lf 16577880275) (lf 16577880275))) (node (node (lf 221203) (lf 864783498371137576) (lf 221203) (lf 221203)) (node (lf 106115288719541) (lf 7896017197248293535772) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 639588121155059724) (lf 761939) (lf 761939)) (node (lf 9445872513900345000124) (lf 1062968268711362572) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 127005875364007) (lf 1008905279020367907) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114341567) (lf 7527136365566029725736) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 1130504672680280102) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 6125057705276382412822) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1140924421) (lf 3162467) (lf 140748629000230) (lf 1140924421)) (node (lf 61026049810471) (lf 1144052854756982908) (lf 61026049810471) (lf 61026049810471)) (node (lf 12175328511995280900106) (lf 8265006131814288850990) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906676941) (lf 1152998479547695112) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140957193) (lf 112163272884240) (lf 140753863868486) (lf 1140957193)) (node (lf 9002857884217955877012) (lf 1144019866924613648) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1990867) (lf 7896107289032050409536) (lf 1990867) (lf 1990867)) (node (lf 16443547829) (lf 140751984984072) (lf 16443547829) (lf 16443547829))) (node (node (lf 1564815) (lf 810742495423397932) (lf 1564815) (lf 1564815)) (node (lf 1007679) (lf 9371810766343270563868) (lf 1007679) (lf 1007679)) (node (lf 1810525) (lf 1130494775464869902) (lf 1810525) (lf 1810525)) (node (lf 141304359002305) (lf 7674584203072756809742) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 57727112241161) (lf 918841538581725238) (lf 57727112241161) (lf 57727112241161)) (node (lf 17248559289) (lf 9298167911833444024360) (lf 17248559289) (lf 17248559289)) (node (lf 7852630117) (lf 1130533261190987832) (lf 7852630117) (lf 7852630117)) (node (lf 3309873) (lf 140747555258390) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 140751985098774) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 1135007169977540662) (lf 57728185999397) (lf 57728185999397)) (node (lf 614467) (lf 7084333445201925619756) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 138001863196740) (lf 6778560549) (lf 6778560549))) (node (node (lf 4899282953) (lf 3178857) (lf 9076861025044543668262) (lf 4899282953)) (node (lf 131404458746023) (lf 783712100156669968) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663115) (lf 8265042160611307880494) (lf 1663115) (lf 1663115)) (node (lf 139104127590573) (lf 8559928836122088685576) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1204243) (lf 123158389325840) (lf 1108004269548552272) (lf 1204243)) (node (lf 65424767508503) (lf 1144024264971190288) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443449555) (lf 8265060184905422045248) (lf 16443449555) (lf 16443449555)) (node (lf 8523800663) (lf 9003083039456151584776) (lf 8523800663) (lf 8523800663))) (node (node (lf 15101075613) (lf 878307491996762156) (lf 15101075613) (lf 15101075613)) (node (lf 1564861) (lf 9371846795140289593372) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 138003205963790) (lf 6241755165) (lf 6241755165)) (node (lf 141304224555201) (lf 9076536752677232869390) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1089541) (lf 3522881) (lf 972878685588095012) (lf 1089541)) (node (lf 828755251310133384) (lf 1008913531800387648) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490495621) (lf 7527091331768779194412) (lf 13490495621) (lf 13490495621)) (node (lf 7047274535) (lf 138004682096710) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 3277175) (lf 1153035866164822072) (lf 13624270987)) (node (lf 4362444817) (lf 918826688060915728) (lf 4362444817) (lf 4362444817)) (node (lf 130305886871693) (lf 8264961099116549947444) (lf 130305886871693) (lf 130305886871693)) (node (lf 1958063) (lf 6789140484234552836104) (lf 1958063) (lf 1958063))) (node (node (lf 12147990677) (lf 819740898585133084) (lf 9076870070726705397868) (lf 12147990677)) (node (lf 135801968418967) (lf 7527028272577902870556) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269854691476) (lf 9371954905720602493000) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1144050111280234678) (lf 7231862344203410636812) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 95119098552453) (lf 819750800632234030) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094074925) (lf 7527046293573482151976) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348688) (lf 1130533258775068692) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178761) (lf 9076861011850404134926) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 1098968476817080356) (lf 10000375941)) (node (lf 1417261) (lf 1144024267454660680) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 7896125292435443646508) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257865) (lf 17181925592) (lf 15638257865) (lf 15638257865))) (node (node (lf 95118293049477) (lf 3539325) (lf 8707800059272789360708) (lf 95118293049477)) (node (lf 31339638464533) (lf 819750793317302288) (lf 31339638464533) (lf 31339638464533)) (node (lf 15973613770) (lf 8265105214304626065460) (lf 15973613770) (lf 15973613770)) (node (lf 1153052362330144976) (lf 972878683709046792) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 963870385950048390) (lf 1134996726765027356) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655849) (lf 6715398554930970476572) (lf 3825655849) (lf 3825655849)) (node (lf 135254427492562) (lf 1130504670667014152) (lf 135254427492562) (lf 135254427492562)) (node (lf 2056427) (lf 972885281047347212) (lf 2056427) (lf 2056427))) (node (node (lf 56628540203047) (lf 1144021519413788718) (lf 56628540203047) (lf 56628540203047)) (node (lf 9298023808193998979228) (lf 7527082322370501181480) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 827459) (lf 1130504672546062372) (lf 827459) (lf 827459)) (node (lf 3277079) (lf 9002893894868871446548) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764917767) (lf 3391835) (lf 8707908128071660404772) (lf 4764917767)) (node (lf 846771849111306380) (lf 1135024764781297750) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311039013001) (lf 9371756733043346669614) (lf 119311039013001) (lf 119311039013001)) (node (lf 59930564993069) (lf 5239505895649074839560) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 11745222795) (lf 98966985670672) (lf 1098992666072973382) (lf 11745222795)) (node (lf 134702859493557) (lf 900819985864507408) (lf 134702859493557) (lf 134702859493557)) (node (lf 1712333) (lf 7896125297933001785398) (lf 1712333) (lf 1712333)) (node (lf 8389566579) (lf 140746615734280) (lf 8389566579) (lf 8389566579))) (node (node (lf 10478164998020038606868) (lf 918841537642201128) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105565532897460) (lf 7379517370382741323804) (lf 105565532897460) (lf 105565532897460)) (node (lf 778315) (lf 1130504670935449612) (lf 778315) (lf 778315)) (node (lf 14093884496544902529086) (lf 9076861010750892507148) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8486322024707295297670) (lf 1135006070465912884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325167) (lf 7527172394363048755240) (lf 17114325167) (lf 17114325167)) (node (lf 1925315) (lf 1130531060959739942) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 8560027923010472411158) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 1153055655092715542) (lf 1335429)) (node (lf 7046766601) (lf 1144021519950659638) (lf 7046766601) (lf 7046766601)) (node (lf 1728707) (lf 8264925065921484406828) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1130533261996294212) (lf 15638241445) (lf 15638241445))) (node (node (lf 92368171745412) (lf 3309929) (lf 972885284000137272) (lf 92368171745412)) (node (lf 1071952929991475342) (lf 900805692213133328) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535388872717) (lf 8265060175009817395246) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324271) (lf 6789068426640514777096) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013723795) (lf 139648916504592) (lf 9076861048134287851600) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 1144026463994478608) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443400341) (lf 9298122889031309770816) (lf 16443400341) (lf 16443400341)) (node (lf 65428660084791) (lf 7674485122781442850828) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1351843) (lf 918841537910636588) (lf 1351843) (lf 1351843)) (node (lf 1564851) (lf 9371864809538799108124) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 1130538755930636302) (lf 16980386013) (lf 16980386013)) (node (lf 3187075) (lf 7674674275065304383502) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 7674728330355460833316) (lf 4630585349)) (node (lf 1044936279962468488) (lf 1144019869408149568) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15369543813) (lf 9371765739143089799212) (lf 15369543813) (lf 15369543813)) (node (lf 7986798631) (lf 138003206504528) (lf 7986798631) (lf 7986798631))) (node (node (lf 15944059559947) (lf 3449251) (lf 1153049060304551992) (lf 15944059559947)) (node (lf 1369129474180055056) (lf 1144006672784883728) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 130306960629957) (lf 7896071253637961613364) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 8560027915313891016712) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838659603) (lf 878307490923020316) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651925158) (lf 9371702679952213475356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 9298167931624653324364) (lf 1761367) (lf 1761367)) (node (lf 7986913385) (lf 8560027917512914272268) (lf 7986913385) (lf 7986913385))) (node (node (lf 125905424130181) (lf 878307492130979886) (lf 125905424130181) (lf 125905424130181)) (node (lf 8389107757) (lf 9371720700947792756776) (lf 8389107757) (lf 8389107757)) (node (lf 193520556802128) (lf 140754333892628) (lf 193520556802128) (lf 193520556802128)) (node (lf 3457291) (lf 6125057704176870785044) (lf 3457291) (lf 3457291)))) (node (node (node (lf 13221666949) (lf 3178833) (lf 8560226089090658467876) (lf 13221666949)) (node (lf 3020201997) (lf 963882476215304259) (lf 3020201997) (lf 3020201997)) (node (lf 44535120437257) (lf 8265105209906579554348) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638012073) (lf 1130538761970434152) (lf 15638012073) (lf 15638012073))) (node (node (lf 774704907278172292) (lf 3441023) (lf 1153035866970128452) (lf 774704907278172292)) (node (lf 93089501971846011145191444) (lf 963865983540641808) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15973564558) (lf 9371954894725486215220) (lf 15973564558) (lf 15973564558)) (node (lf 140753462165712) (lf 882780298453483528) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 3825377289) (lf 1144000075715338268) (lf 3825377289) (lf 3825377289)) (node (lf 3825639465) (lf 7895990175650529263644) (lf 3825639465) (lf 3825639465)) (node (lf 135254360342678) (lf 138003205914632) (lf 135254360342678) (lf 135254360342678)) (node (lf 14020088513050675216444) (lf 140746884169740) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88859811120685952352403462) (lf 864790088998453300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523358271) (lf 7084369471799921393704) (lf 8523358271) (lf 8523358271)) (node (lf 942147) (lf 138003206144036) (lf 942147) (lf 942147)) (node (lf 3490073) (lf 140747421040660) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 1153055656032239652) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 1144031966183538774) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 972891882211803272) (lf 7896026214343152943150) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 13429788191944845590572) (lf 7231754255613330292744) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1171591) (lf 107214597963792) (lf 129756868476998) (lf 1171591)) (node (lf 103915996881045) (lf 1135007169977434128) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085556937) (lf 8265105215404137693238) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852564533) (lf 8781587002582412951560) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832345237) (lf 1008913530189774888) (lf 14832345237) (lf 14832345237)) (node (lf 516157) (lf 9297978754052024352796) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 138003205947404) (lf 1810643) (lf 1810643)) (node (lf 141304358953199) (lf 6789068429939049660430) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 22542605918217) (lf 864791188308672547) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047702584) (lf 9371846801737359360040) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1597603) (lf 1130538757541249062) (lf 1597603) (lf 1597603)) (node (lf 3309863) (lf 828744799506333718) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 747687702794911780) (lf 1335431)) (node (lf 128104447402149) (lf 918839888039215168) (lf 128104447402149) (lf 128104447402149)) (node (lf 11953832472922519257092) (lf 7379508371979579588652) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443547845) (lf 140750642249755) (lf 16443547845) (lf 16443547845))) (node (node (lf 109962438189190) (lf 3244397) (lf 936849882932101176) (lf 109962438189190)) (node (lf 3154485289) (lf 1134992876326060048) (lf 3154485289) (lf 3154485289)) (node (lf 100344237589254090412032012) (lf 9298122879135705120814) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1648386740300070958) (lf 1153002877594271752) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1946329107) (lf 878294296783290396) (lf 1062977069904658536) (lf 1946329107)) (node (lf 101717107957927) (lf 1135030259721961488) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443449541) (lf 9372081002112122585152) (lf 16443449541) (lf 16443449541)) (node (lf 140204310421687) (lf 6051198665889813790732) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1351717) (lf 1008900880973979692) (lf 1351717) (lf 1351717)) (node (lf 2056371) (lf 9298167905236374257692) (lf 2056371) (lf 2056371)) (node (lf 16980353229) (lf 1130493676355878932) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 118756785831950) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 9002893903664964468772) (lf 2483200005)) (node (lf 3154468875) (lf 918844280247222339) (lf 3154468875) (lf 3154468875)) (node (lf 12027664485213765386246) (lf 8265006130714777223212) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257831) (lf 1130537660848177232) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143965709) (lf 3187075) (lf 1153055657374416952) (lf 42333143965709)) (node (lf 12282405043) (lf 864785690750451728) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 7527172400960118521908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960209) (lf 747672309632122888) (lf 16040960209) (lf 16040960209))) (node (node (lf 10256777044238822162438) (lf 918820090991370268) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653868811560468630) (lf 7084324429206577840156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672278) (lf 9371954913417183887446) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 206716105818168) (lf 6789149493632830849036) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 6641602578041397330052) (lf 1008901984982138926) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559197) (lf 7527055300772736909352) (lf 12953559197) (lf 12953559197)) (node (lf 17248821469) (lf 137998776188950) (lf 17248821469) (lf 17248821469)) (node (lf 3293453) (lf 8560027921910960783380) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1006706695) (lf 3277139) (lf 9076734923155465437220) (lf 1006706695)) (node (lf 90673421238057828838834188) (lf 1008918479804039244) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12101532530700077023240) (lf 9371954890327439704108) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040960235) (lf 1130538762238869612) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046286980775231620) (lf 89620666875920) (lf 1153049061109858372) (lf 7527046286980775231620)) (node (lf 101716973740197) (lf 864790088797028368) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395921) (lf 7896071254737473241142) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577896691) (lf 1153029265873731592) (lf 16577896691) (lf 16577896691))) (node (node (lf 153935386165256) (lf 783718705078321192) (lf 153935386165256) (lf 153935386165256)) (node (lf 4362543145) (lf 7084360458003596869660) (lf 4362543145) (lf 4362543145)) (node (lf 15101272265) (lf 1130537656016338952) (lf 15101272265) (lf 15101272265)) (node (lf 141304224653533) (lf 9076734909961325903884) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 100616656707719) (lf 918841538447507508) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575607) (lf 8264961092519480180776) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 1130537657895387172) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 1153049057888632852) (lf 3440925) (lf 3440925)))) (node (node (node (lf 747680011046158471) (lf 3490145) (lf 1153022670817132582) (lf 747680011046158471)) (node (lf 3154436111) (lf 1144037461594194016) (lf 3154436111) (lf 3154436111)) (node (lf 8560262142083443753096) (lf 7379562416274619760686) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726061) (lf 8559919828922833928200) (lf 15906726061) (lf 15906726061))) (node (node (lf 1140973577) (lf 109964249595920) (lf 140753058463814) (lf 1140973577)) (node (lf 9002857885867424759972) (lf 963875879145439248) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 9371954895824997842998) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 1044953869933412360) (lf 16980549861) (lf 16980549861))) (node (node (lf 990895282651824268) (lf 1144021519011135528) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 516147) (lf 7896071240443822080028) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 1130537656284774412) (lf 2056403) (lf 2056403)) (node (lf 1148555360443678910) (lf 6789140487533087719438) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 7046766631) (lf 900827140072210486) (lf 7046766631) (lf 7046766631)) (node (lf 12953559225) (lf 9371864816135868874792) (lf 12953559225) (lf 12953559225)) (node (lf 7852597349) (lf 1130517868027969592) (lf 7852597349) (lf 7852597349)) (node (lf 3178801) (lf 1153029266813255702) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597579) (lf 3408193) (lf 1153012775078117412) (lf 1597579)) (node (lf 101716168319113) (lf 963875879145463872) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758963909) (lf 9297969755648862617644) (lf 13758963909) (lf 13758963909)) (node (lf 1892455) (lf 138002668585030) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3285391) (lf 140749836959800) (lf 9597722763)) (node (lf 3154452497) (lf 810740295393411088) (lf 3154452497) (lf 3154452497)) (node (lf 100344827939109294114897932) (lf 9372080992216517935150) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958119) (lf 7674521149379438624776) (lf 1958119) (lf 1958119))) (node (node (lf 10537312403) (lf 810737553593761820) (lf 140753327816812) (lf 10537312403)) (node (lf 135802102669479) (lf 6420223628153316507676) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832672917) (lf 9371864833728054919240) (lf 14832672917) (lf 14832672917)) (node (lf 140204310192311) (lf 6051207673089068548108) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88255274414894044227608610) (lf 1144008874291871788) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362575925) (lf 6641602578033813061672) (lf 4362575925) (lf 4362575925)) (node (lf 8523620447) (lf 137998641971220) (lf 8523620447) (lf 8523620447)) (node (lf 3449251) (lf 1153035863346249742) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 118758262226980) (lf 9463472261)) (node (lf 15772000427) (lf 1008916274136809539) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 7896107278036934131756) (lf 1646665) (lf 1646665)) (node (lf 1108016365787996326) (lf 138004548747372) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 1044942872669372484) (lf 81000834017446539126980612)) (node (lf 16308953267) (lf 1008900880973791248) (lf 16308953267) (lf 16308953267)) (node (lf 16040730827) (lf 7896125296833490157620) (lf 16040730827) (lf 16040730827)) (node (lf 17248919785) (lf 1153012773199069192) (lf 17248919785) (lf 17248919785))) (node (node (lf 12282159239) (lf 1008892084880695324) (lf 12282159239) (lf 12282159239)) (node (lf 3825655861) (lf 8264916049926136627228) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415315) (lf 1130484879457419272) (lf 135804250415315) (lf 135804250415315)) (node (lf 1040507) (lf 972878683977482252) (lf 1040507) (lf 1040507))) (node (node (lf 8412526040113556504708) (lf 1135002771931029550) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091061) (lf 9371729708147047514152) (lf 16980091061) (lf 16980091061)) (node (lf 17248821457) (lf 1130537656955863062) (lf 17248821457) (lf 17248821457)) (node (lf 3375377) (lf 7674674278363839266836) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1543626759) (lf 3473751) (lf 1071975469576732708) (lf 1543626759)) (node (lf 103915460010125) (lf 1144026463994478659) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668906181) (lf 7379508373079091216430) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943787) (lf 140754334629998) (lf 16040943787) (lf 16040943787))) (node (node (lf 1215980696489771014) (lf 94568939094032) (lf 1153055658179723332) (lf 1215980696489771014)) (node (lf 134702322573477) (lf 1008905279020367888) (lf 134702322573477) (lf 134702322573477)) (node (lf 1513262256791060496) (lf 7527172402059630149686) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16577880243) (lf 1062924286098456584) (lf 16577880243) (lf 16577880243))) (node (node (lf 221195) (lf 878307491728326696) (lf 221195) (lf 221195)) (node (lf 101717107974313) (lf 8264952078723155656732) (lf 101717107974313) (lf 101717107974313)) (node (lf 761931) (lf 1130481581190922252) (lf 761931) (lf 761931)) (node (lf 9445872513899808129212) (lf 1071975467966119948) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6715398561535624495238) (lf 1008905283517022260) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819292335) (lf 7896071247040891846696) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 1130511269750145062) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 7231862349700968775702) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133315338245) (lf 3195235) (lf 1153035864956862502) (lf 40133315338245)) (node (lf 61026049777679) (lf 1144052852273938499) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679563) (lf 9298023799943902789678) (lf 1679563) (lf 1679563)) (node (lf 15906676909) (lf 6789041405042750504968) (lf 15906676909) (lf 15906676909))) (node (node (lf 44531361882121) (lf 117653515821072) (lf 140753998102598) (lf 44531361882121)) (node (lf 9002857885867424645268) (lf 918844280247222288) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728659) (lf 8265042170506912530496) (lf 1728659) (lf 1728659)) (node (lf 1135041812513980596) (lf 9003056017858387312648) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12751913102) (lf 878300894926897196) (lf 12751913102) (lf 12751913102)) (node (lf 417835) (lf 7527172387765978988572) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 1130504671069667342) (lf 6510321741) (lf 6510321741)) (node (lf 17249067233) (lf 972867688995258382) (lf 17249067233) (lf 17249067233))) (node (node (lf 3825541157) (lf 963877534855512118) (lf 3825541157) (lf 3825541157)) (node (lf 1153027620231151800) (lf 9371954888128416448552) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 1130534360702631992) (lf 7315693637) (lf 7315693637)) (node (lf 3375413) (lf 972891878788300822) (lf 3375413) (lf 3375413)))))))
set_option maxRecDepth 524288 in
private def p41477 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c40e652b98c6e472295bd27b20a510de95a843720ae18b48fe52a78a32106c8174437a54e406402e92b501121eb440d88a1107e4adc7f18437063e1a4e0a69024886f18dc0c8840503ce09cc82c86930c52414c3b787270a5e10da349c405087614bc39387630ede414c32a8692a56f18dc0c8832b0a86079c39382730ec641643b790530caa18a434952a780ba4ad49538088a56b00bc0158fb52567146481752b1805647f2957c1791ef94ab635c9058a55709dc0e552a9907a4a3c0e552a78f5a4a9640d883f242548f61f0923ca54713ec2a752a18b7a156294fd0570e5e145c82a529d8a323ed294dc54325174a2c2ac52998fce415294bc13508754a560b68188a527463441b5271917249c2948c14d1fc54a3e43687eea51b48dc415528b8b7a41622a0c5410af54a2621c91eb110d4a1e0bd839aa50b01d480c903d0c6201c47be80030002497a941c27903954a062018603083549fe3d6927d903620fc21c527b8ede416293cc405086d49de27d854aa4eb1b5c30b85f0883301640178419011212240a480f701fa3ed47be926d1e5549ce20188b9005e49c6416841aa4df011c936c16d243949ae01680291e5549a631685310875499e43687aa866b01b404a433386660e3c19a5265807e48ca931c60b0ca1495e0c69256a4c3051c0068090a4bf063413b81cb24bb037492dc7ed24b322943de52578c4e01940e65255844a0bfe235809685f70bfc1c482faa4a71a8c3b8519787ce465a928c3a5073e0e8460f524f88fe1322926c10b0255492e41a9212a493186c0df450d8a1a15ea923c09f019d491636b86fea4871b5c920c6170dfd48fe09c810f247b0bf41b3523b87be0cb2882d10522013d867b08f3ea47302e45c54891903622427b0cf610e6a3d6a91bc8b7106a10e20d0c18b006609540d05105a20a1cd485052258dae489291ac12705f148ce04f80d2a463027c012472b8e861d043c547278e4e177c395522f832248b631e81e6a4570f648cd522991a620661c288291031489e18888cf101722bc40552258c721dbc392522384d209c411e80d0a4431c94391832b0a91487e1908548a43b027c068521b89fa1b8a90cc193047a00928fec05d23f9485e18281cca42b005c2f852138c6210e62028438a4231014034843aa41f0adc1cd520d832218ec2f8520b904e1e9a8fdc44923f5482610c863b00de078a73dc101020639ea3f0c0890fc2481e45c87a88ff722943fd52058c8a072c901c827110d480645b87f6a3f747cc8fd8088a3ff47ac42751fd880a10e4044883523f722dc3d351f98e5e38e28fbc453088e352a8fac23b051536ae70082c71b5547ce202818d0fd220d40e6870b087522f61a4835919a51e6e45e879b23e321c42d448ad91821cdc3cfc79f11591d361d2874ca3df16043a551ed880610628f5c8b7106947a61828bd0a3cf062c0d0474d8e7a1d328f2c06d0121478e114823103a602423a5c73d0e95478620185f9089a10628efc50b0af5477637d875c81b30fa43ba40d581aa002c06c51db8b22107c25b51d98e861c7c3b951d78dee1bc42f851d58e7e1c1c3b2455f875e19b43a8449f90ee21e441244998932157c24f51d387ba1dd23afc5970ebd1e4e3a0875d0ebe1b5c30885f08133063c021861905d6087c0de40978132002404b4791800e1e4c3c844a18146128406951d18036028c0a385450af5473e2d5876b239b232443747cd915e1f328e5c3e70eed47260c8831d043607928e3c5fb03411476285851d0af5471619587e6a3870afc1cd51c18b2212e28dfc2b7065d46f61df83c3037d1dde3a18776a377102c0c78051004946e627d857aa36f16442bd489b910e22dc44d51b59b1615ea8d9c61b00a210c2418c86d106146c645c87e08fcf1b5c39447998f321f9a8d7d17b083546b62bd838d02ed46ae2c6847f09ca12da8d4c5890b0631528d3c74303ce18ec31e8776a34b18f40f251a38322079a8d0c0f10521467e092811f00494676078919b84760a428ccc5910a49465e3a186b10ee9465627d852aa32720bc3dac8a50f69225e4528896a3231a043428c54a31f1d043af518d917220b242cc8cb10b1462e3ea88708feb22fc3fa5189a27621c2430c87910c1461e3cf885ca30b218443c880ca30720c443687e4a303165c25d517f876a45928bec803115e1f5a8bdc82d117222228bcc3cf07aa31da899c5d12266224a8bbc6ed07561d3a8bac803115e23028b9c23b051945c62e98724a2df1e84462516d815a198c8b2516b8c721c928b4c8c91175457e1d4915ea2cf064c0ca839aa2cb08ec1365163890615ea8b0c74107861a243b051438e7a450a8afc73d0b121bb43a75145879645128aed14907dd456e40f87d5917e1f528acc1a50776099a400c8bf1001455e206840f0af5455616b914ca2a704543728526a2a30adc8a6514f917a22fc3e5514d84760eec1cd514b82b616240b35149a276207a3d2c7a510b214da8a3c3cd079631aa8a2c2b30621450e2c4874e90fb1f7c413c8b70fd11e8e3d188268f1f1e3c43e85d0a283042c012513f89f6149a89ec1ab045944ee45f88bc9193232c4645139815a09b289bc3bb04d144d62e88887226722dc43e51319192232c40e47a18f421f6a3e0c7d5117e1f02897c15b0b060e8c0b345af890212d22d6c5af0ab616b2896c485098d) (ReplayFast.packedGroup 6 0x1ac7be82770c62063400b8019080a413c3de86d30dae415430185d120b21ae435f92968f7b17c432986952559106634980550012006481e8419087e413c6e68445209a40bc306851908623ed42c885050fd2187c31b86332032414c0c681f504f205240e58fe30fda01c44528f7d0f7a03dc070809b25ca3caa3f4d03d08321114817904d0d260064004904f0c1a10fc28284310b2214647da80551b9a19440f4924b0436406431881491fc601c47be827701ee49c43f488b70fee0ab42bd84a509464c24795489591722252925d03d24964132349d03d0d264b7c8265323808a0252990c8b70f712276452889ca5bf413c92a92dea63f094c2ff849325d54b7e755904f0832111481785191f6a4b7c31b901903ea05247f1861f00ba0634319905304f2072c3f688a50f7a183421f931f00963cac07e81791efa4c5604d80dca5bf413c20c8eab088a40bc306840b087e373498a80fd25be3caa98aceab262a413c20c843f088a40bc30686510436406431881e900ba4c7c0258f2b02f23df404d925ea63f102c6e68431263b1644282931b88fe15ea98cd20105594c5620c8445205e14647da81491fc51a4e349904ca5f710fc04852e3831a4bea349c69320794aae0208094a54f1fc440d88a08d271a4c9258eab203240940f9863100d2063420c843f25c63df413b81cb0fda22943de92ab01c2026c95352e382f24b8a989c52f08794b8e9258eab204a106421f93131fc54ad682b853108794aae07992a7a5ee3caa94ec0450121492e20c8445205e1eac8124693a09a40948278693253a415c925860b0e624152349cfe3209e409420c843f0d263aac10e9314a497413c31b9025083210fc92586509023232c4088384a53b413c31b819108320cac0f2924b843a3aac222902f0f57053c94e44bd8b2212f220cc419209e492c98687aaa5230c041b5928587fa41623d5d04f083240f494890190c623aac3d580711efa01540fa80f724e21fa445b87a7250a022294bd0530caa4142938c18d03ea4aaa3d5d291203201547f1903d1d561eac040904d256a05247da80770c62101407e8f2b25c6146481792a7105649c445b92bb106a4a5a3d5ceab1fc6413495a9291207a406402a81f5011218c420287ad0f56206c436883f0fde10ec09a92baa5c31b5c39152919d56413403a8fe32496086c31b903d00aa005c95a81491f6a4a44202831f20ae20b49345291880a37341b4836b03c20b6417283d907360a0c82992d9105b20b441b524ba07a492c94852cf83d2025a925d04d00de40640358f7d00da3f8c812840500aa00240098dcd08d6052c7da9319249622dc079882b1e564b840b6902f01a24b3c2448414a63301bc80c902500da3f8c181806b1efa2b9c13b835315962b6415b923aa52340f4755904d204a0154948807520324ad4202814f1f6a492c45b882b254d20b645c882d254f4b3c95353058b8610e2980c3032575106620c8eab209e4c04986902526323f8c98d930501214c6e01f8f2b01e64aba98cd04d08d64c4e9898090a62f01040485315812a4c4e020931182963ed2296c51b20a914a6294856f0a594a9603492a5242d4c3e1da8266a6031064755904f26024c36982930b844a025a984c25320a14c1e020808ea6034c04982c46b20994c06812809106920d641a9804126022b9a981c0e124b220e2980cad915e60adc1d982f4a5ff48ec1ef839505154b4641688b900d24b4297ec03f011d4bee0e582af240348043f452f987160a2a97bc03f01214ab69569052886f18dc10e846325a510668278419086d4b1e205804b258d4bd680c927d25754b3e28c851b259e40ba20cd04d01fa3cac07b8f7d08324b8e6e692e1205e180c82a851b1f6a052497152f386420daa978c2e505b20e6a977d26d242d4bb623f84caa42f063490b52eb8caa19c2966c16d01a14b2e29787268833020420c903ca393009427f857a8833472420c9018a51f10141859269257649b6947883c8833106482b805d01ee3df4974883d10da1fbc95d830b25c5472620c9057032201746e680f701fa3df4795809f25d220dc45c882d2392009c017802b205e3ed420584b1a4da009425884a5021a15ea8e4c405209a18dc965902523924b347f152e98c5a10e220cc41920794b1e259843088334b1c80c841920994b1e31a8191258e03dc7be814d25c54b9e25892e5894a15ea971c1791fc54b2e0a792caa54b4a943f8441981fa3cac07b8f7d00b63734970902f242620d445b87a7083149c620292710fd51066202805b02f23f8c9098149106e3ed445c8047105a1062970c40b0c1a117c96fc04b08624b7625884a50a0a15ea96dc40308354a469489024a5b318a421c526d808e03dc9368f7ca58305b402380d0886f413c9608436a4fb49f43f852cf8c064152194c05d08710c96192832907354b0696090510bfe40bc2fe90550a2e413221bd04f259e10da96bc8b910fe174296ac19103c94b4e3068650a59f40f40f4820b204a4b3c0fa9018a5a320dc90952cf80ba10140c88637239207947f1831f20ae49a441b88b9105a413420292b5259b0524965d2a71f694b260c6805b242f18bc90b52c7a04a086c962c31f03c910de82792c1086d4b0e31891fca5831afc82c52bf880600bc20d52bd84860e6a903d207105910de828903d209a10dc82752bb831a)) (q (ReplayFast.packedGroup 6 0xf2003c78d000d1e563ca80068f2f1e5c003504d80c64b6281ec06d25f940be03492baa04b063c9245019832248227f1c7452435068630081a09f6b1d0c9294f7d80d2484a3afc7410ebd3cae3a191d29b9b063c8de46e38e8a1b8a122c19304891dc63a187708ee71d0c3b947758e861dd20f1c19103c507860c881e0837f063c0df41bd831e06f20dcc18f037106ee0c781ba83bf06440ef46618e8e19823aec7410eb91d6e3a0875a8eb31d043ac42c1832a0b020dbc18f036d1d863a0876091230ec48a14431881610c2434c075234920ee03a92b8905b0f8c8ec40d98e8603623f8c40b23651f1e2cb91608a5b018c0348f74883312ac21843f3872a0e4419740dda07a03740318f7d02f20fca138c4fb0a8d09ae135838b04e10fe635386ca87e703747f1806720790abe0b6812b0036033a140c1f7240904de10c809681bb106481e813701ba10fc221904d205e145c82a872f235d03768268f2b083240f4312852d20ae037480c81f723e622dc0f2c8870c89037609b82af204a037420c872f20aa41640368dcd0322086418e836b06d2077c0f283f307f20b6c31d82808a5b3cac1579025026e106481e862501ba4b142a1832120321c9c0fb9205256d0abe09b8419207a18941ad834925ea1064448904c826f106481e80dd1fc60abc7da814b204a413409b843f088640bc022851720b20ff4048806b02fe0e3c1c3923c826f3f8c1578fb5209a3cac0a59025021240f406e852d20324a2c96282191076415c44f85310f8e41641fe836b060204da157d03d08320abc22192b320990abe7f18419055e4064416852da07a10640fb8625080a21a440d87f1257604d421d883d10da223c95742af855e409406e8219258a14b296fc04508d920b62fb85f910594b1e30992c6a2a30f7c8a847db8fb60e1443c8816a51703749629057043201bc20c903d0c4a101421d92690a5e3f8c18e928a9e573cac20c52c580de08643dc52af8832189495752b590361fc2957c1f70c894ab6106864491231ccc82b863d0a860cac44852a9890612e294fc31707354a6e23f84b8a53301ac0484eab8c723aaa902c18d04f24812901d2030c894a5e022846106694a4632b912ca4fb189493e428187360a04266528b81ba4a160a3800d011d46960c8832b23494a0e9448644a4f715d42a7526b83220c7c31e81e0a49711fc26347b983221ee220dc4030bf2106a416c82d205d147e31e831f0fcd143628f850ca45b063413f81caa39f0ef40c441cd831a0732795c5f71e55414e0c692d904fe4aa2827c62524fd3cae82a85f90a2e40ba755c76f0e45228603a8191065648b2448c4190e6a4a62434c83f083221763128438906b05b4095482d8a4241523fec0eb00491eae0c692828a8314cc2b6885d115e21a2296d05708321cbc82a905905da0ff41b642afa09a106439a852c83cf17e4310864481bb0374826417181fa022206eceab207a017420c844b0c4a10140b8820f01ba40640f39025055e14bc21d883d10da1fbc94892ba855f079c812841902e219042a08fe3251611c4157929e8963189494442afa50a4bca0f3c0dd20323aac81e805d0832112c3128405041e05347f181e70a8614bc82b92ef0875079e75584190c821eac94540dda07a3aac02e8419089618942028171041e19040c881e7204a0374297843b107a20d443688b70ffa1e9c4168fe300ea0c74448924b06d6077c2388fb507d609cc25882ae905b40f4755805d01ba05244168fb48f7318f496240dd83ce409481e8eab083219042a08fe31122037423845419d56106432081491f6a413c94541e7832240f475581e7029a053c7f18fb500ea154c2a041e7a07a1064755844b02e2083c32081e70f571eac23841e7832210643208dcd12ca1cd4399905520ae416436b863d0e461dbc36586110be2141c28986590af505c620c8641046222847f1822b1d5640f444884710aa60376448805d0832112c18e8075032237340a3801b001a042c0878fb524961eb43d3817b02f2206c45b8f7d107e1ee407b92d920a618ec0f38273050603741cd809b07ee3cac1b38171229a107c06b489180ba10642258625080a0c7403a8191239e14bc21d8835116e1e9c9258fb50a83042c02e8dcd0a2a15048ab8891004e49ac0518024a497017420c844b041e00ac04480f7255d473e0bc8f7d01ee2c04573870b235f4a6c82b5051880600bc8d748a19d5605247da805908321904450904f8a3211c2258c04f081606446e680f701fa3df47958073013e12c2450d28b105b228420c903d0c4a1014225882c914300bc959489188321894202844b251620b6297882d087521fe3d688910c891fde44887ac8fd31ac48e545098a1215ea3dec5910a4d1b4e02784310a3e4c6a349c59f239d106682784191d564c3481e869308323aac03790190c6201b47f18055080a413c81281f326021fc440d883f209a1b4c31a92b48da71a4c20c8eab00da3f8c81286d3205e146498846d38d261064755806f203201b47f19025207a18c402a840503e64c043f8881b107e4ad43498055207a1064755806d1fc601bc80c81f326021fc440d88a1107e01ac7be82770c62413c369860920a21ef4829927b0bae101498987228f7b195434a46d38d2610647558055207a01b47f1806f203207cc98087f1103622843f588b910fe) (q (ReplayFast.packedGroup 6 0x11ac80d8f7f00c2469481f452d817a07a421f852d1f0240748e39040a0a740fc230902c8a5b02f40f4843f20a63dd47bd86270a5a3dfc2308f7923a34a249045053817a07a421f9053202e018c312843923d6221c904901508c24742829c0dd0c4e07a48b0503b8bf21914443882724253f767f0903a9f67221c7c1d1eb1ef93dce01c92da9edb05cc2bd40bd81ba02f47d98f8300de3f747b98f7b00ce414c04a8027008a00fc0208f791e163db424792491f0218dc0a592631eee3e1496286031f0e10749498876a493019c934505380de3dec0f4821d04323e047bb862520a622248c68f7f25ee3c2c7f28f79029614647b650538c8a48242fb8f791f0a145c7bf4fdd9f06414c7ee51d5a31a10723ddc7bb01c141568ff84dc9fbb037405e8fb324923f727f3c12102253f9601a91d49fc31b5c7554fdd9fce3f843128063087220e44298fe501f641542704f839fba3e0c7bd8f75017a3dcc7d9809703d2089495d4fdd9f063ecc05e80dd012e07a47ee91c723a24a8480f4fdd844a4b627c1cfdd017a3dd47d98f811f06037297fd17b082947ee0e6926d08753e0e7bd81f70c4e47ec7be810123d63c2c44392090c8a3de42fa92c71f0547ee8fd8f72a5774ae47bb4fdd9f6602f406e80fb23f63f7292ec4dd0c8a122495d524981f647ee580813515ce474e1f0817ea0af09dc0e54fb3812e02f47d98f7301ba415c8fd92490a323db4112814b1eed3ece92e8fb320a7087404b4fb3a4ba01bc82b80bd01ba474c7d98045012a0864829525da4ba025a0e7c63104ee073a97ac04525df183421852e18d4e133292ed05701ba4a8480f80fb03d2415c95092e12095481631386312081414e8e98519240a052c829516181f647ca82bc0dd20ae49747bf5057a0ae01140378095043a458292ec0dd24ba4c2c8b052e58c6a194292ec0dd01f6497481f901b25c318c48f9528180724a0296cd0231fc2405c18180fb04ee2b9c97f8acaa57717cc2184fdd9fba01847f08fe703ee469295cc30323b94ade05180d0a5670ae408952af843a4ab60378092a51f18d4970528d857a044a8a1d143205207dc809528b8b2249d62928575096d49c623f84b6a4d300d48ea862525193c7e78f8fe71fc23f7c3128063006a4a348ea526190a620ba92ed02703e6406a92dc4830155494e6e5857a9f673f9c2238fe0817b02f404b47bb8f7649648c68839020f4c148f640bd817a08748f281e900da00340a3830124a6010401f804501ba041c8ee8f7501f63ecc9278afe820f3dec79480f5020d494e8f2804501ba415c95080dd2096110481d52499ef611047bc40bd817a025a8d3d1a7204546f682081f7202d02f68f2803f008a009c06e81e923a602f47c08f7b1e163de43129248817b037403691e5008a00fc006814723a6010405e80fb249e07a418091d323ba018c57f8fb3065646f43128439107247ac92c888701be026c9048f269f673c8c2479014817b009c8208f29205a3ecc07a809b091e475441787b5017a046c56c835f056e0bd481183b306b22bca924d1d5247f45ec9044f25a042123c79251d3a3a64104226902ca47b48242fc8039111248868c692daa437121c265521380c209dc31381caa41317e43225205a052111c81151fb9f02111c7bd51f380c209dc0e5925b01c947767be91d9a4da40ba8bbc277013618c48bb51d5891e47828e9c447088240ca8e8c52d1efe469480d51c780c646928a2d1451ef946f67c090691e5e018c316809b087220e492c80dea367184c21851af8aea1322083cf7b202e3ecc794818d04ee0184018809b01c21eec92c87ed0392072c18085cd028e041c3c851a7841a41028d2cf7d0c6209dc8a2517781c2496c0e55161a07e111c82d5145907e4ad40e55143841a07cc80e50598c76078a82bd03f088240c20e7d25d039d41562d18558a0a73edc2238fb2919715c426448bf821648fa45cc62f23f522de00991d08da7102c36948af8c7a4882453c07124c10abe02382ae8503189c14048a58bea4ab2451c62920a5227e22f9322910b06448d3441988161062441c05b24e12206205927490f301a49474877880a49a2436c069260121ae0c591c68abf1cf42af48678e824772432c5a123a9059e0ad81668ea71cf43a9419f8316067a0cec18b0339068e0c581a282d3056c0b4416b82b605aa0b1c15b02c505960ad8164882b100c20a44178806105a20ec4030839215e19d9144839f06340e741c9831a072221dc4050875072e0c681ca8ecf1cfc3b3476d8e7e1db23b4c73f0ed11d9639f876490531cf48bb474f8e7a1d3a21ec40508791d4639e87508ed71cfc3b5480f9052203a3eec8290fb91f4641487d08f8b20a43e2484590f221da40dc87910891f3e43c87ce8f2f206c3cb47ad90361eb23cac86d0f2920f6436883c8f6f21b43db409d91460272426c8a31099210e45188428f87228c3e1403d915e00f2420c8af1081200e4578802902722fc409478d917e1e32424c8bf109120564658814900f232c40347af913e1eba42ac89f114d214e45288528f6722e43d944f9916e13e223ec8b708f9001e45b80068ba322142e848479106174240bc8810ba115b6435856c902b21942b6481390ce15b227cc85509f11ebe42b84f888fb211c23e4385902e0e123cec81507091e364098384813b1ebc04e403d8f3a) (ReplayFast.packedGroup 6 0x10dc85881e9043e089410c906d2246421c2fd862720b21f7c8d888271112484c7d388a7221e191422390f8914f447423388a721f110de88e905f08d63e0488784371ece04048c98223207241b4135900b049e479455c90f9008a110486c5039825a3e0488784371ece040482f833904460874836826b210e0ccc1278303156910de88e905f08d600fc8f2900b086e436428c9060886f417c01f9193044641b401d8607223a11ac9579087207210dc82387eb2362479c82a81a3048e3f6416182aea073417c72b81ff03e641b481c9086a327447417f905ea0d3018443e9056a0cf14bc2dd8558a0c3052c7ec4f819f02417e88e91230e6a44a428b90d921f2110c830908700de448c88e905f221e119c39a91290a2e43641068437262e48f47ec4f859f0a47b2830d123223a417c88787352252145c86c9045041a43e422180690502449c26191a51f4d417e88e87352252145c86c820d086e1134904888721f23c7c82dcf83210d3c7e22680df1ece00fc904888723d601bc78f8438886f10dc891862521f110de30f911d08d63e04887843703d207fc328860f20d93e06362912a886f10dc7c09086886f4474235861f0672395c0378437043a40e486c92ab24c641b47ec82fb058e2f1422090f8a0b300cc12791e6a0ab00e416381a2a0a711ac02182230669229e034806d0122009c021803f20da3d9c12791e70fbe209c8f5902f0602229c824c52f0879411e03283030399411688e85f9208717dc86c851722513c7e0318fa71e3e023c10a906ca08318640de503b8776459281cc223008601bc7bf50378c1e06ea797c60300723cba81ac591253540ce4198799034540c603486310f5540b67c187de9f673ecc3225027807617ec96d8f85a31a3e12811c83b2161097e12f81b6a043443c86c860d083140662fd8644a02f130c8874fe5808602427dbc04304d53ec630391e723064b6a7d7c86b1f1346c47c2c8890c893e0631890f89eff18dc30792d503c606f48a881ba9ef3186c0de4f7785322b3a7b9c467012d3cc630d81ba9e5f4b4496d4f298086023a793c5b922553c7e01d85fb0c8a22248c691b123da479c244824724c93c2e313903a8f7718c4034869784f24512329c6850d9517263128447087220e48f58853110e4972144c2890b8b18ec8d145098512416206fd23f1fc902f628a850880bf02f402f80df00de03742e2808f007e0404785441b8c7a471205ec05f01be02f406e85c51efe10fc23584611f02106c7bc45c580be037c10e82191f023ddc7c284cc883701bc97e852d1e15017e06e80fb01be017c10e806f25fa18dc0f18273017a118c235843f01ba106c03190311e5a026c24780350f75106e06f805f017a118c816821d00de4bf479480dd091e10fc2668faf0d66410a02fc0df00de02f421f80dd0d2e018c2e28219258a4bf402f90691e5e18b407a809b087220e492c80e104e64064266405f8b8a037c037821925fa1a5c03180dd017a10fc3128439106e463402f80f5011e009c022841b1e4d017e06e869700c602f421f8625087220e492c8837231a171406f806f04324bf47b9865308c23c7c2e48f31203209cc02f80e100064b6a798c0630c4a10e441b918d1f123c9c79892db0006405a7c4c0630c4a10e441b918d01363f9480b90348b9301bc10c92fd0b9217dc2fc90370a363ec2329c063087e189421c883924b201bc10c92fd1e5a026c80b80e120be09cc80c45c58d2e018c06e80df00de02f421f865308c2171481980fb1e4a3cbc01f8f89091a3edc833489b84ba196c44d4fb7899a1ad48354f8981ba10fc0318f251e5e041c01c8f891f6d3f761eb83fe9e4b00d42478106913b16a44098870820f1374428884f231a47ac08345c580c6189421c883923d6214c44e88870b8a03ec79284dc8b8b48243228fdd206a171434a4f2583d2083497e8f249fbb482432290210bee1ccc81b8fdd2071405e031904d04f64c0a329c697017a194c06f5015856e0bd2791c63d03c51a5e06f806f017a10fc06e90531e461a5c10c92fd1e5203d42964697817a3c8c82985f901be10fc34b4fdf857e3f8a7c4c0e509913e1e466876a80bf3f7c793805f26293dee12185f09eeb15d426540e588fe121c96640e381ca00140714f73863a077c13980e49103415421c465380c6064421f846d204e416c39987350c4a418c8309065087218f44408fe11072194c82f889d0d2b09ec34a46978c82469c81187330e6a4124823904b0c7a1b5c7f087230d2e411244dc0a104891a5e3b1862104f61a5c44d86449e473e24820452d9fca123c98240df817a10fc06f8f751ef618c47bf846b08c23e047bc81f71f66482206fc52d017a10fc06e8f8700c6405c07d901b08d6118480e90150c4a17e421c88371072463492c885301be137401f92fd0912004c9668f7281bf03ec791809b01bd405e7c38063017a10fc06e8f7d04ee03ec41c925901c93e1e7c39016a07f13749308fe49f5f17fc04d803504a602fc8c991ec9f0f02f47c38f8988d640fa7c3c43f208246f49029213104e221c90490529f0b1ccc39a8f871f0a3f847c44f739ee63eba7d8d18d00c610147d88f270212026c95d8790a3c312348f05305a4c21372980c59125b311fc25a52bb9fca00c47d8528980da023a934c8cb0b8149260b081888a5b02f421f81e90a5a)))) (q (q (ReplayFast.packedGroup 6 0x220e7ec88832246073c84380551e0607f40158fa700ae03dc90987ef24ce48dc044488380aa3c0c01581cf210e3e9c02b80e3110641b40f790f90c6203dc82b87ef24ce022422492618d76443a441c2210c1e038c31980551e0600ac0e790871f4e015c0fa80f721f218c444186510fde10fc9338088a4bf01348d3525d842e06f292cc39b224f1b6c160511d83c6454496a45d580ea0c7496a4287809a186417981bc839f01547818fa701ee015c0e781e9050e175487c911d00aa3c0c312844b00aa3c0c28c92b11fb117560f480551e064364228802f0bf2022491087a8850f0a0c07141cf9f4e038c0e78283a2461ae489541cf81c618ec0e782830d4e078a141c0551e0601d489341cf80aa3c0c10780f701c618ec02b8e57216217540f092d5050e0a0c87c80150012220483681cf07360b5c16085d70379175685880551e06083c07b80e30d4e17520e7c0551e06015c440906d039e49647b348818c4a112c44045d5862e0c6c071863b00aa3c0c02b81e30026002487c844b0c4a17548368881805a17ec43f45d59cae175492c8f67039e220292cc62500aa3c0c225802923f917560db81bb05c6175491fc2450735197e32f8244a24f05348054f898bf618847c490588d2f053c85840e3a23a038c02a8f030d2e410e02e90f88d2f48fc02a8f030d2e3d9c014825f02e1038e933888f247e449c07191230c42097c3229209208521fe43f8088a47f038c8918055246e3c0a34bc0e3224601547818697246f112c87c51bd808e05b492682c3206740cc96d46978d2e43e2440c25907351a5e02a8f0300ba449c07191230c42097c34b804b23a2436234bc0551e06449c07191230c42097c34b8fa7110203dc8fe50238e6a44a2440c4cd00aa3c0c016802f20da436430d841908b2447234bc09f00aa3c0c02e912701c6448c3108697005e00ac86c8fd9259a1224255910f0206220234bce570d2e43648de910f204644728dec0551e06449c07191230c42097c08191fca047144428284c10af53c7e31092828d2f038c89185f900aa3c0c02e91270c42097c94140e380aa3c0c8de8103221e03f47b3920521b200bc87c8f1f04be038c024906d0c0e4b6c024906d1e3e20ac4198f830f32408c84340e380aa3c0c8de8103221e03f47b380e321f23c7c893862900ba097c91b8697210d48de02a8f03240a436487c8f1f00ba395c0398f7f20da408c91b87dea047181c02a8f03005e068c8f382c3048e0abc7ec814920aa408c80552058c1a116c20c51bd81c6015478190f9237a111488e90d90a323f648e2c0551e06052479351bda24e43e412f91bd0f76421a8ded1bd21b2449c87c862900aa3c0c071825f1cae01cc8e2906d005a47f28e2c0511efd10660258418a37b449c87c862900aa3c0c12f802f23f9418630290589eff085c7bf47ab8c561eaa82fc16d248d038e89380551e063e9c02b827b01ee038c8f5932101c2026c7b3906121f11ec602380ce81c7038c85891bd00aa3c0c07b805704be449c3d387b1011247147b3809b20be3f640a490f9201618a441d925f210d417e8e28f67087e0154781920520bd482e22290f8a40b46f4306804f234e10c48368489049e02fa8e2cf1f21f146f602a8f03004e00b4015906d1fb2469e110860f234b0ba40de40e380aa3c0c0719193805e00ac86c8fd922ef146488e50619e3e413282dc2c920b5038e893825f04f6015478180f700ae41843d3932101c5418602a8f030112053c88e8fd90a32417e87c844521b1416e30281a2a08b111421c50398c5200a407f91fca04312043305017856e0cc278fc0551e063c7c222804b21b13c9e0bc900a886f022490581ca84bf10dc793912300aa3c0c0fa820b0402421c858906d1076013412f900a9f030154781814d029242c41748fd89e4f01541078f02886f01547818437040241b278fc0551e0610fc2248445204110de02a8f031e3e42c421b81f5210d3c7e02a820b1e0510de0f480551e06083c891860f107606f480582e904bf05247ec41cf85c6097a02ad11d086e073c02a81e908d6448c0fb90870a5b01bc97e4437a59e015687c81cf007e447421b90b100aa18943189123210e11ac11292ac80ab447421b90b100aa49548914055839e00fc88e843721624114296801300de01ac8438fa724261fac41391b1110e229c8878467012e087c83680550886436425580d30a32091c7ec803710d5015688e90450a5a01bc843806b1f4e484c4138887114e443c23387ef107a015421d852f1e4e1562296c1cf007e0244822911d087e119c230910f21b2229c78f905b110d073e0e781e9086e42c410c90870a5a402c03282252246189c10f906d1ece00cc127886b0fbe209c82b8fa7039609e489391b11112411487c9017114f111c32241cfa23a073c7b9910e839f3d9c88e81cf114e3e0404a843f08c211ac87c90d92246189406f4f81839e3d9c022804321b241b4135824f1f01229e080805500de01ac87c908722ee3e9a0e7cf670202134488e84372162229c0228461012a0154037806b21f2421c7d381eb03ee026c8369123039e183c180865106d618cc1fe86cc914f3d9c080852d2016436401a848f012e10fc87c8067020d14b67b3911d114e4a5c86c9039087e119c235910f2246040429650399ece229c04b4f8189a2123c25e8ba6914f) (q (ReplayFast.packedGroup 6 0x1cc91753e38d46131a9f0c6890ebd4f7e273929aa7bb02dc0b453db85ea4f6608e9218a7af069411853d587d205fa9e9c04904c606fa257c4a3095e15ea9e8c2130f710c56308939686270c541bb8312913f01bc10e889ea79f164423f91b8a79b0b340d14f1f80d23c7a910c03b2441480e90181caa797138c927514580d24512451c06911454f2602480cea78f154c75553c58076181c8f353c38d0a034290ac019242945163189144a0ab181c82a53c18236058a9dfc6270c894ef62fc91eca77712a43f853b780924eda9dcc71f066d4ede30a826303754ed603584c8a76721f48f353b1807e024a3f0c7e123cd4ebe06d84c8a75b17d40fe8644a75716241d88750a073112481c531984f24c643d551838076181c8c18174a727184c022845d27254ea63129208a307460c8f653a78d6a0ffa002c48f00094b0e57f8a8f01762ae23d9c6a7051902fe0fa92c2800b110401a84dd1e4a214400287b3017d4e9631491fca74702ec55853a1a3d60ca29cfc5e50d15220602e8880a73b01a4140539b809e49329ccc05d08754e5e32b920ca72b184c22c9393895210c29c8c5dd0d154e3e3cc85d0a71b117c328538b8c3214aa9c4cab9167202dc61e5387808a0104292409b813603cc05f487f80ba17d4107844b0c4a21fa903d2070111226644c883123d94e1613d80f305594e0e31b81e29f5f080c7d75381816e23829bfc06908860a02433c593077e219a9bec0bb02d119d633a867d0be14dee2078548a6f3184c3088522a6ef13ac970c0f125c14dd64058820a6e71d1c32ec65d0af54dc60c9819105154dbe2c19086a6db04ec0a08024a6d713ec2a98524a6d3090414851358816103425a46f98cf619cc2f846f38de61be42f8466b8b3e3a6c8e685a88ccf19ac3339134a6cf16742cf8d10a6cb1a0425d53638b064d4a74dc3d31d354d861e2859b0e821a04273847f0ec2477e8ef84b4a6bf160c9a9918b0b514d762c1935326b7462c2d547c58f8a21ea9acc64708d94d5e0648176a4f749ec267535589ce4bb29a9c3ad016a05a29a8d0c51dd61114871534f8882113c761534d83a20a3a89ad1350c894ca61e2875ca64f16143d49328a1b3166c99342938d620a3e1498391051d157e2bf90d90abd4d2e34084b4a693074419953478efe465a9a2c70919a5078631e81e0a687160441453418a06044a99fc3b9231d4cf603981dea6770e9c0cc835105a94ce624380aaa253045489452298e7e1c2415992290ed14cde3839335915a2242999c7371fb21da20dcc61503714cc6994916f02d54cbe0e8828ca65b0acc19f82d0a657186430a87609d37167c74d53298cda16143a95327878a463a992c5850abd4c8e1bf824905a14c6e1bb82d0a62b0ddc16953138d1a1daa988c1db24751e563ca8846a61b1c5c38e930b8cfe19dc2f851a78b42469a984c3cf0ed14c1643085369167211445951c587864712981c1a505e94b4615b82f8a59b075c1965185a30a0c4295dc57509714ae62c7875ca0db0eac836874ea38b163c8e252b18c760782941c6a507ce0a340398290a4ff23243b55261857a482e27f8112a3f71e8c45a51c58f0643e28d3c7070ed1464e1d885890cc61d428bbc75504d145d60d282f6a28313ec2a4512b90522d62894c6e505f1448e08a82faa21f01cc01250f98d06463a86cc8c5216321142d250878236059a836d17505a54166466913b1051410e17e9023872a09a2805c39104d13fa639b8fd98f3e233a283c5070af53ece38887689ecf04d41884f0387a63a6e38487689caf125c42687d890c3218446848838c3206e23d4c8c3109a126a369c41109291426291804f23650a0e0e8828a84bf183c0dc40658c863c0202cc05900ca01a40338e9a80cb016475b80651d39016602c805b00ba3fa20bac60720b104360ff905881c71834369405780e2450202ac05701c601547818e57098a0434017802b21b214347ec410d821a038c02b90f900aa3c0c261910f0892220c12f8fb2821b038c02b90f900aa3c0c261910f0892131444185090506097c72b87a90f4e46348d891eb1efa10e484385c3032201cc10b821b20da42c482c802d20b6479c0d18f672252091c163809f1fb2011c29090d923da122406b817522ae15ec08680249f67040c0444fa780e2042c8dd4f27a0b203f43f0488380aa410c781450980aa3c0c82190f900aa3c0c8c980551e06448c225862524fe1422144c0730511142612f80551e0602240818883221d0a0e87c80e30506142483685fb01c6015c0e790870c623c9c12f8fb29e4f038c02a8f271e05142607180551e061424793d0f90896112493091228a1343e42848fd9238a015a284cf27224601348d3850902f2015a7c0c52f060247ea793c0551e063c9c858814f1fb20a1c8114f2780ae3e9c7c08f269f4f0db41fe912a9107038c26180568d2f186c22c84188a13038c02b81cf210e402c12f92b92161073e039850880af015478181cf210e1a5c02b81ef110601348364057a41601547818fa700ae45dc86c802f250602243d38827039e421c82b920b00aa3c0c7d3805722ee4364017928301121ea48c685c325b54a0e7d3805501ee3c0a905d17721b201549058f02a2ef45dc34b48838d2e073c84380551e0607bc0fc81fd20da42c48d391228d2f01547818fd911061a5a91bc0490375) (ReplayFast.packedGroup 6 0xeec8b3839b261a08fc8e4949d8c9606cca3e5283823a048c012519ba93a29da88ec6a528ae0f9c3a183bb047645348cd917322ce4a0c15d863d223a193c0d2915927f208c4342930b011a455c0b9921ca99b1644a3154cb883e12f2a64c64b0d9548d61de9234a98f0eec1ca82dd04cd531637e85f0a987049c0c454c181d20092442c8a1110a01cc9ea54bf834a08a4118808b110952f61448885297701d40bf54b9826a05527bdc39507163deaa5bc39507160bdaa5ac40d099d52ce17b82f9009a06eaa58c995133217c2a57c341185552b625d8459097152ae2c28589171546761f3919ca9530eec093859502ee098c17d4661890a1982a53c2b90049529615d85f085b3497453b915505b2528ea4e94a1986e0a6c63e549f8b22107ca198522a7d70ebc2c493eb2855527627586a5293703c42665495854a2f8216cca7724ba4554a4a82d9291522de2cc817685b30b6445b467da76e0bf216cc6a50cfa0b640c4545b8dca0bf28e5c7cd02ad472638e945a85b30f9c3a183bd0b32459c8e5915729220b640bb84a7018603248e442d9877a459c16c8123023a0e6ca49c241004952460e980ed051d472e3a1836b2396455ca4848b783121a94a4d83e70e860ef49fa835f0c9e049c2ca8177239622dc0469492a9371a9436180d8a92b29dc92e9155292a522aa4cc5910969525e2ba84c6a92b13aca2493f4a8eb0a34a3a8290a9230ef415b9490a927012c23848b781a648cc45b817ea9230f9c3a1871d0e2e3deaa47c04b08ed3dee8b38f7b073552361588395061e070414a548b85420a9c6075481879a5202a42c12d03820c4aa3ac07325a94fd615482a7175545569fa915528e94c3635183e3261a1dda8aad48b0d7e1a8c2758a23144e0fa43bb9155261a0dac0d28189099a03a40778179245e52128aac6a307d21ddc3a191552335522e35184eb232e1b3c63e864f29130a7c5f05475a7ea288c51384eb0d461b2c325864f0c8e1d0c1f49474a90f069411553f5a7ea1a8c27594730e860fa49fd87770d7e13341dd916701d203bc078817928d20d7c0d2922f03125216115808d004a520e15c811d241552061e58c70a2ab0eec8b3867f0cee45548b980ed0f72502c0c4817322ad466e1f3919aa8ff0aec1cd547d884a1bf430e547b8bae174c394547785760bf2a13d42705f951be44b87e2a7eb1a8ca3793f50c96193c32386c528e651daa3cc39b22ce08fc2f8547787761d0c1f4916728eb51743bb823f0be21c5c1b55473881a131aa2ec3bb28b951c65f993dd165551be27586cca8db455c90c546b8036051aa34c2a905422eea36ec6dd0be1519e047928928cb01ac9ea515584760eec8aa8266a8c7107c25a5461814a0912a2fc55322815176134945985ae0e6aa2bc3e90eed512e0938176a88b05b417e525d94ee3334658925d2896198c1d28685198216143a888c70f4651141f386a522e6515ca2c545b8e2e17c292eccb1199a29dc92e9444a86f1644a1b53f589d61b2a92ed44b0d4a0f9c1d2823b22e6515ca2c881f0faa44ec92e8cc109e2510420f84bd16be02b49fa525d847645cc4ef89e30b0a4f743a78b5f0dca0f042ca916504d2031c887816d24ba13fc365852b08b2149aa2bc3570686515aa2cc3ef07960aa4a2bcca703a22f22a2acf7f04d5514e27184bca8a30f2c8ae544f8f460fbaa26c891022a1b94294544b854e3072a24c6a5288f193c365544585423192a21c4e323b551061e080cd04d950fe066903494ef29dc667543d86860fbaa1cc3e1073550a60d293f905e929de69d8d15074a29ec53b94292872207c15482a1054e2ffc64e8c570cee19fca0583c928770d641f754398cc634541d2913b0ea216146988685054e315aa14d4291a2950de20f92d8a86b0eec0d293f905f950ce2ba84b4a8630eec09380cd02ed50be056929aa85b0904141542b8b124d4aa14c2a905420a9c5ff8c9d18ae069411d91368843108430e5427872a09baa12c69b0d3e17c2a11c4eb0d9d50861dd81b3279b08ec134469d8d3a1a842f84f2784023c9a792c4411e491a4e39f86929e3f111c78f53ad8c4e4eb2991c3a72645229e31288a681bf113406f4f0b889a3c2a302c6052799411602e9044a6cb165c9b2538d8c1a4e32843c3a9210d45d61dd91749f13080c7c440e5808e0392440c20911013ec601d8fb0a0af018482b44f9881213e23d7c4090f5d02760af809c88fb101c23e537d875a4df27d9c3d31f65507e1d893f4a7e316349f8441b8a86106a92ec60f24b9484e0fb921290ef019c43b53d38c2a4f4a798c0511e614ca62cd9328a5eb118c97a502580a240929bec58726f950762c383ef22b64df2a0dc58328330ea42d4918b26dd505e0928176a2530ec42c487d52276059c8948890a477074491d4fb38b423ecaa0ac3e30ee5504e23f84e509954f762c393dca8230f94078817ea81f167c2d4540ba81617c43a282bb2299503615c910ea81707543509172a8131e0479554078b3a160c2d454058286474aa01c58d09ca1702a00c5a927ff47343b4428387be0a0a9fec55d0ab60f3c38393050ed14fee35180d8a7f30e541c481a504d1443e1468291013e443a9fbc3bb20460bda9fac58902d14fce342826ca7e311fc27284b8a7df2dcc05b8cfaa7db05a49f5c7dd118e1d429f4c4ed0b814f9e2a885c0a7cb))) (q (ReplayFast.packedGroup 6 0x19bc1dd94c12af6069413a8191030225142e282b703b245d4a74947d04625574859547d877655ec0c08191128a069415b917503b2075c10e94d9012251f48159219027205faa3ec3bb056e53a40c0894502f20cc436b85f10c2251f22e2c1a50b8a48c611886372976468a2e2c19100de1714a6c80912462561e27584cca46353644a281a5077648c417a89452b0b0484a515231872a0ae49189158ab07351c1068d50ab0315c4267556f8d8a1ae4266555d877655baa5dc0732975530613a9559056e557413a83bb2ab20adc03a81790272078c2f0863b2afe53041cd8129243155fe2bc84ceaaf706941dd83b12af645d417a86e5022a22448b7914aaaf716241d8839527f24564a76c66329d909d613a81a5044e536411483bb07fe55ec8ba94e90c1655cc00c80170dea55f632485f0aaf71afc9fc55738c9e024213ac66f04ea0adc1969573177604b415b83bb03022d4404091290f9655e61ad8156aae709d433782b7065a06040a1829f07760adc1ff8b2b17f244a446695650f022ffa13ac66f2ae609d2abbc6350eed09d60c083bb07fe09d45dd8c7101020d1475a8d4703ee07ac7648ea70d8a06c43c08ec5193a040407d87091cda39fc765921d279e1c9a13ac18107760ffc14f8bd716561e041e88bff06921c2413a8eb50206020c83884eb17d509d61d8815b0e7a09d413c8767119a44a4158878caae755ccabac06d2a7155ce1dd930725fa023c0d882f52ae30e5413354d9834a0eec020803f29b154aea958ebeaadf06cc30582f6aadb0e6c2bc80aaaad718f403981e2aad31a3426655678c6a1c92ab2c3d5234d0b7616e839aaac7201c3e9556188f2126aaafc7a1283d5576198863d03c6556e039817eaab3077c99e94baaaaf0eec0d8812305e955560e183451d69537606394dcaaa7020c67f555180da051a337d53f0cdd551e01f82668cdf466c689866f06c6551aaa7c1b327ed4a160369284aa9b00340a3554b83ba0a32337c66f2a7e551e5fe829f193553761dd816d0182529c17a509da2b20304a6e466f834a466c6898a7514e20eec1ed866f056e45d4a74909d044e08c40ec860b21671bd42f8466f8cde0d2467a50ad80260342337d19b1a260f6c33781a507760adc17a9175213a08c43278d250a36020c763509d94e229d415b92cd034a0eec17a80410122193c11481d9205641d60909218a05709a41cd8745261519be68983db0776069453a8a712a8e19bc11d8269284219dca05466f9a7633d41ed83bb07fe069412382c319361c24aa5866f04623b2c32780831a4919be33786b9043a42cc13c90748cdf40ac0f48229215a17142fd909d2166067c34787e32362225c444866f114e015436190a4aa970694aa5954984625524114554b834a192435f87250dae4fdaaa4c06f245d171603785c4aa8f344c1ed83bb2a8b1e041ff51bd807646f2966c13f2599466e1f5919aa8631664a185543877622dc06682e904cd55061f2914ca84319fca10519ba33654fe11d91a187ca4682a9ec0c704cd54ee0a18330a337466c1508c9aa90302b4a25519ba3360f3c1d29481118e1e8ca1d5481a3360f3ca3483a5031252041ac83ef103a23241508c711e06156c093953aa9b345641ca82f4a33751a40c4919b29030d7c1dd81a5056e53628cdc2c323360d64a409469074a06241f7881f104244ec3e682a1190e020c0ac81150b2a50c4a9d8585191d54ee3a8874f0cc61b94a1a544b8b2a512aa9cc06b02fd54de1f1871f2a3154d61f19500aa6716142488750a4f701d493d55318012077aa97d1af0a9154b60f081df00ea1532a95ceb303e23c02a94c3df04760eec0d2835f03a209a48b986b3045150f61e5943ca8b70454a2d5527826a1c44189552587d22212a91c2b902160bd2a90c4eb012d547e1ca82fcaa3b0e943a7551b8e3e1ddaa8cc6a30eed542e0ea86492a160a3aa8bc5690ed154569ee93531891468635391a0aa271a0c9fc551184fa1d9aa87c1a504d55436342826aaa1749941175509a92e1522a83d1570f2551d63f494750c7a0a32a82c1ab05e91ab61f386ad051a18f4a2b54bd815a09ba442c885297a515aa81c39104dd54063518774a9ff1de48cb54fd8d021d7aa7dc3a327b950be2738591285d53e60258524a9ef513c469540d871e0e54a0654f58d4a53ce273924aa9e31a9c0789354a9df0654a5354ed815a4fb28cec6b1233953ae342926ea9d31d1c11f839aa9cf1a3436554e589d611d2a71c06b012522de06688b6a9c30aec17a54c187760e6c17a81b1243152fe607942b16a1528e07794c0a4bb16243a8427d86fe09f4187511d8572453253bc5890762536c0b347fd81da1ff216cd19b14ee497416c911d29454c360919356a23b447451386a3261a515a88ed11d18fa52241f4864f297d537e40788c6a9b745bc44854cf8dce4b5aa64cb5127ba323a329c4f10ca5466e8cd8a7724ba0b64a6781892992522aa69d12d28c21332a64c3e90d46515c275947329b6534c3a183bd0736459ca6454d9824e0bd2a64c23f0d4613aca6c930b299217c2a6dc3bd29b553760638024a9b70fa43a191670d46536ca69c64729a5536e15d839509d651cc9858269225a06cc2f854d98dae48d2a6bc41f26d553562ca9156a9a70fa4a5f9468a9a301d40f154cf8d46515c275947329164c361f182b70e86) (q (ReplayFast.packedGroup 6 0x122405b804d02420354ad194a304fe3c32ad1c3d1132a26644038313061e04b4158947d02420be2ad0d3cf189d52fe035808e936f0ecc0eb8c9b181e52fc3e987dd1192231c1ed959b0f024fac9928c9d0cc6323c2c895a118e2565415b82f902420bdc0268c8f137626dc0eb94dd259a528c012848309ce1322ad0c3d30e121d9c346847f09ce4d5494d84b52b3f012c923559b87b60ecc1ff5149a2922242acac6fb2b2954ee15b953aab2b56540eb959b05362cfaacdd5950536566aacec14302fd566e0eb8c5523520ec40eb899513321b9444888c50f42545423f84e70dfa1bd4a1284c6ab330f74a805597a9b650aaaa2c3dd2a89565637281d72b29562e3ee958aab2b326c5a894db297d557e1ee955eab2715e40538485247d5636308860b0d8d3a9675a8ea5040e3af2ac4c5770ae61492aafc7812a015376a6e829b053e2eaaa6ecbbb054a303a0ebc3bb03ae53742cd955f2aef1a0c3b0555f8df6075aaaec6332aed5376a6e8188aab7551ca875559a2b60fbaaa3c0472445532635494c8a15b4bf401f90aca8db04fc09c946caa0f1d047da80d90c72541aa44c7090e6d51a6a349488a017402c1ff5543a51254e404754bb87760b5ca5d553d825a5042a6cc3d929b153b61dd81b12a7953ae1dd81b12a8d53760eb878510ce075aa6cc78507fd532635586f2a983004c0ef466f8f0a1a0c3644165816e05920ebc1d707ca19baa38c0c1015551961d893dca7b3082c10781f520e519be0eb83e90cdd4a561d8914aa3370ce437287368cdf466c9ec8d1503ae0e441c7866f07760f8466c9295067252240d29159031209a40b695430cc61c2417e8d070dca1614456874aa52b4f648cd81d707220e3c1dd9489034a456494a82f4a7b30f6c0eb53c38d0a139c3664661a61619842f8509d8e0e33ba0ebd53f03ad40ae03a94109f53110c76c496b9d7e07dc7804309856e0cb20ebd19b03ae0c248158a27213a0d7c10c821b19b2549468a878b0e1206247d4955b03220eec8d1922f12d618ec7328f090d920e6c07e825d1ed53ea645081791f5203dc784509da91240ae1b1835d2ab13cee04181568613466c1848c7d053e466c1848c7d03ae0ce45f0835f19b2427479d93c307a20694384957520553cee8cd830917c242740eb8c7d1e764f0ea808d149e772f841af8cd907a2069419c87091e7640ae11586410c9e33fc39c879f0106233c75f82790ecd3cee5f0835f19b21c245138a23031225ac1e881a506720eec112902b27860bf43728f3b1fd21d9c3469422a78701049ec502b873640ac6f88e650c7209e472f509d834a0c241dd878b213a06248aa822b0c92193435c86bf28ae4fe413594e902da485436b82fca2ab01b4a32509da3360c240eb878b22aa06945118a27077606244b594e9213a08ac324864d0d721afc2f8945704d61b5c0b69434a13b0eec79dc091007e512a4b5c39505724272184c1d70cde25ac1fe835d06c6060418494d906123cec04080092aea53741dd80811ab60e6c19c81b3278609649f6c0811d7e3a8c73e81f7061604047808efd1e123bd423292e49e770eec1ca82d727d90c2600483bb165655d418494c1010603f4081941f0fba231c5f58b2b0b120ec412387510cc6488c20f84f1219e3ec406e4f21815a557a184cbbb2aea0eec004947116560ec40ad8bd707a20ce439e82e92786530407e941f0fa653241cd823304b2204479d83091e4153266e181491b5d53065dd80ef2b1951c6595858907620eec1ca82d729d925ae33781d707fa0d741b18181298225aca388081053e5324a6ecebf03d63acaa64cb510b120ec41dd930725fa0bf413586e50cc61a143a9916f299151c64b594c1077651c2a6cc29f18e151c61ca93ed84ce02b41348663053e2d44918c3b10b124fb24b5d4c106720eec5dd8bd7165648c4aae947112d604a417e86e52a022ffc83ac709266925ae1dd83392aba25ac4b794dd026a2fe40bf907529b20e6c9a09218a0eb25bc1dd907504d253ac13354dd92d625bc1dd94dd0b120ec408a81672af71f5c3e68154a8e32cac2c483b107764c1c97e82fd04d61b943318753118a1e843429470a4632cac5eb83bb02f25574abd9231073608f4ac4812905fa1b94ac680fd2b23536ca0f558f8d7611baac6ce8904ee3afaac5c8c70ea556264b5896f067200949b6810b17f20bf438586e5266955ee595858907620eec944903d260e025c006804504d60bf40a386630dca1d4c2a984fb118a46643d09470aabb16241d8839529db09a4a768266a9830ce41dd818f03620b5c174808f2786557414f89bb0102356ca60555d811e25bca6ed4c129b325bc2bb92310226009404f8d5b01fa35eaa60c39b241648629e1c18f025a05e49e189bb177631c40408d5b073608f49b68c950e16055c3e487d1100e22d418981f70e7152ee12d839aa7870a7c096818f12de2f5c918839b047a09649b68bf90e164f0c07e80f71e294f0e0ab87c9100e0c4c13b8e88a463356c07b8d908b8b4f0c1334275917623247d941d7a3360eec13a8a27144652eca4481a524620adc0eb82f50312048c2e25231a33609d4a5d9489034a530491854bb84ea52ec0d28227298353648cd8a23144e0624aba85c5834a0eec2e254bba33609d4a44d48918f951f6a51817ea7b7517c39445c5a9ba45641ca93da84eb) (ReplayFast.packedGroup 6 0x4c4245ac2b7038e075c5f082a727ea26644ca88b497c30adc61b8a2714460a945f088b5a47656e49668179027250b4012416f82de0e548d081c6894f203c45a42d998aa0a9c689416fa9664cd416f83bd038e129c3a186a522ce0e6c12082d905f2048c08e816f22ae1ff401293d500ea0a3a16cc1c70d4a515c1de8743073609048b382c30ec60b6479981d70dae40aca5785d90ba656c43948123023a4db43fe817ea95f1b5c3a183bd0b2a478cae0915729c2557431e822ea0571a94a2b86d70b2a1bf48f195c129620754324822e894f071c353933529660b7c1de81c703ae129c81585eb0bb21784a828998894f4cd43c594b305be071c0eb84a7133252ba253c2a7077a336468a83490e12381485c82a50e4e1b5c3928be10b2a512c27d86492a1615ec25386c8a95f4dc43c583bd295e30ac62b8e050e12478c1cd90b9292256e41208727004a4db4a415515a9ee1daa815c3bd05ee063c17c811d0246071c3fe9369051e40ac0125505a9c20a9c51354e19e6617c41538a22a9670f940e35493854a2ff299cc241267152360e88228a6e3064c0c8828ca66b060416f52bd890a46e28f1c3bd2896049c91b51a9877a51fc14681d50be142ce0ea828e9e671d1c95e4bf9827e04e40124a71872a197e07894112b8e01d414542df83120b7c15b83b3038e0f641ff878121660a9432f8a7114ea2ff491d91a9259a05e409c82f905ee0a0c02694928cbf0ecc0e383d907fe1e0415b91a905f20bdc026818f1e661a343508bf9259a074491d832f02f2050c1418723073217ac32f4bf9856e2ffc4b78b2b2252048446687fd10ca56745fc4f33856e3ccc4b781210ffa0a3c9b481db004946a637295bd03a248ec799832f02863f82859c2b7038e0f641d981d718aa315c59f9129119a42cc8d4923b1e66050c3468865189d46a60eb82b718aa2cfc89487cb175657141ad91a90dca0be408a8158a3532cfc99a8c54a1671c0438383310286313a799d23b1e2705e49a6465f87b20ecc8b382f907360484a49442181e250449b4936c85bf071c21086a705bd10860e381d70cbd0b7e78982a505be0ecc0e383d907fe1e0421081d701e20f641d9937105220a3c9b48395296e0be40268f332922075485985eb14f6280c39283490e123d0a859c025021605fa799cbff17ae52cc38483490bae174c3928f429e27071c35381d7038e315459f83b123520b7c2108f130fa622eca8a87950ea13c4e1d983d907fe1e0462b8c2b0e120f4c4ca89991192201c7d98c4f069246840789411291a0904a5b82f9009a4db216fc3b3038e0f641ff878108421b9481095cd21661af435a922500aa09441298f331af23d5c16f80fb07360a1478950b3838e075c32f81c7084203c41d981c707b20ffc372878120420a94ade95cd26e20a44147824303aa42cc2eb8611035a1c9402a82511e6542ce8598a7519ea17c41a486d71e8542ce3729597128a42ca810c1c703ae572c32fd4f10cbd10861d9954503ae03541d981c707b20ffc8109075248e033cae49371003e09049b4947f0d721ad434e81ad0842478aa3fc74528fd41d6023804905f540861d981c703ae1b9483a94e12b9e4082a70c3950482033c0239504a04303541d983d907fe56cc11882270d7e192432686b903220a4481092470022011ca7085f0ab670f641d9818f05be18640d59247019e0a4400f95b30d39573e1ec803f248e033c3539368ab9b5734acb8cf50e1234eaae6cb6d0e122e62ae5cc552b222cfa83ac1d720ea2eacaded5bd17f941d6152835b18aa315c6159075167d571eae38290ab93491c067801304824da4ae3c28b0c764b5291cc5912371197e91c8b3f016e3122052c0a50cbd57160408baa81b3166c86c95070cae036291cc0b52471071e0eb81c70302522aae1c6e70f1d57061de95bf024600fc0bb55bfa2aa0242986c599077a4c32a11c64f284553763ea9352838f071c0eb818906c65372aded59716553d9e3858f66ab7713ec29585270aa64b1a430c8610a6556e61de81232a0952bea578c36ab6f1bec91a4a5394a6295c0125237ab6248dc17a55b583021e2aad9c745073556c617a861905f156be35194f2ab5b1c042a755ab87c20cbaad4c4cd098e05f4ac955a7890e133a0e3c1d7038e522aad2c4850d155286a5182b924154b361f092cca8730adca1c548ba9165282ad1c229046201bc8d15481877a5202ad0c4e70da1071e0c081c6ab2b0f6c1ff55118b2e54420e3c1c7031154463408760a3831d049e741c7838e44ce3c28866838f071c0eb8b3f05362d4281ac143061126de05686632381264e1f581888f2b198c13ec4e72069071e13e8188838b071c0e2879484fb26dc0eb827d0536315213ec9b7053626dc1d9959503ae09f415b83d705ee0be402691331325452e1ad808102b144ce1d8811522961f4c46481d7132a26641ea91a7189e5614ace427d83ae26dc1d9959518560f6c13e8993aa8a315a13ec34907a2075c4c989970b120ec439e815b0e1209f48a594652a2a045417c82b1072e09fc45d88910ea21bac3739511119a233c3c6880b04720c3c33881c7226554468d395a084ff0f4446488072a22204213ec70907a226544c98997133216241d8873d02b61f4c3ee88c9100e231c3b388910ea21a44347827d0dd61b9c3c7881111260ac433882f705f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0c1cd8781110a0dac16b822b2cfb0ef4932944aaceb1e0447a83e90d460ef43a1916702f259d4b3dd6772cf351ac069944aacef569c9b6546b802651aab3ac7810ef223d41f48885077a1d0c8b386a328ae00340048123028e1c6c38a84cf099a11e42b8848509a213ac36186c502ee17c4ae080ad0096012430e822b0dca59d45d18afb15ea4c9c55b5675980e31e463f93278cda0ebc99348f5935e261c14d88f495370a6414e8a9a97470a6c14f8ba2901b20344144327864e05fab39c59323ae1d72357c1dd0d5e0a3a92ec3b10faa44eca0f925d015a593a8d4c6ed235159c63e987ff0752046c84382d30afa1b943ae431787360c5c145424984921e32b37c1d9045d59b62218fb0acd7186437f566387c61dd2193c327073503661f48743078a459c06c4327864e598a36ed1570dba15eab34c4c308d9598e08786df058156ceb3195b29fb33f6439c5417878222da441c5950782031ca0b41b9910606e43ad55eb87ca57aaa8bc143282109fe464873f2a2e09fab33c14100ed59961d28750acc70eacb0cc8c92c3215a478156618a02151ab2fc59523715976a5792f6acb7010c8f254418d0a5102b2cc33d05a5589e1a69626a7c30f0c9f0565787860e6a94dc4c325350446088857aaafb1934abe565387d21d0c8b39653231d595619e8310aca719e4a8356518b2215ec252852aac9f198c135564d8db61bfa8bed17d210d1f6e15987daac970e6c0cb96498562562e1d4811b2b16421ab23c04702551b863708503058159162ac8528ac870cecae5564183a20f7c8b95515879e5452b1fd63b0202040c73e563d9f3e03dc77a563b9eb203f477a5639803600340685637876a1a0c3c296358b26463ab19c68d0ec958c611d962f81e20a0ab16c39f2c2d58661599618ac57156c41456298da2130c3645627a2ba457aad0c6852b4158961a59559210d588e0c78191045158761ed836907fd46060d380cb04d5142e3a0859708fe15ec8ab87c70d1213fc285961d2301588632094e6ac3f00fc068561d819603145fc947cabcf04d4af3561b857a0cc2b0cc73f0e1209fab0bc3cf2c2b0d341f75613903a584646491a6ac1f0f2c1e78cf6ac1b102c206942d26c90a563468294ac1723348d356098dae1c92b03c807290b5044a429020aa370f8ca8d560587ae0d841ff42d18dca0b42b01c77927f55806401879cabff1f6c0b155fd867a046c0b195fb8fae200c16995f98dca57de2c9875cabeb198c2c9933eabe70a0c1ca923aabe31a9c9a655ef815a1e52142c4ff09fa0b02052c285014957b60e8902087e707441f9934902f20a0aaf5c807102208cca0880f1025a0a2c0e0830cabd301e408255e787a61c449138fb2abcb1e048cb55e38fba231c414432386460a2aaf0c0492bbf183c0de42d1832e0b42aeec60f04d5576e33184bcabb313c4a6555d78b125756a22915eaba71a1413e55d18b12421aae7d41110d24082ae6c81f2b970f2c1f7516d876216243ea913b22d9572611991a0ab8b010409555bd8ba61bfaad9c8bb105145b6a0f916d0ea1197e11d83e50cbd3de60288f78ab171f5c40182ceaadb010400a812aaaa7182c37f554d84662042a82c0b7233152ce1ec83fea88b23143d09086a353162483651998b120ec4ac5941ea13b09b41348049208140ae00e800f01a134de024804705e9075e0eb909d19ed075e384870b1a6d071ea57954d01a505be8cc94452aa605bc1df8741038e0f948b3859b03ae52cca8887610cf619cc35a9491235254140bb8123023a40ac2f5956caa0b05b4ace51a987ca0e5415c829123520044a82559d87360bf412081ab01a54cd64649308a3334cd40eb9198aadb455c7bd5553a66a06227bdc3e5234240840ea8f7aaa170be402682f6aa0b455c3fe54e181fa0562a6fc16d276e0beaa59c6fb02dd52be009800901a5524e39390b8a88b219c0b7542d803e004406753ed877e1bec2c98760a66b44cc0b7531189d6191c238525b8b2212ec2ba852aa24751fc2f8480d8aba14da3e7c2410186496a16cc6e5224506d6307860b05f505be0eb816f036a0d741af9198836b05bc0da836b03120b643c581c70d4a515c1f283bd03ae53d40789411234240849b4839504261654a25812701a6133c17e804b0aea106c29242d9836a0b640e381d701ee040c041880d054e1f3c620480d820603dcaa987cf81e213ac7cf42d9836a075c16c81b502de4c443c58339038e1a94a2b870103ae53d4a089021025a070499a82a718560c4c40687cf02ad4cd661b8cd91a0e0c4ca6f9324a04303c4810531182de06d41b58189038e075c1de80f129e24684353828f072a090c10c821b04263a2436480f30d1639f43089444a3334fd4a4a8c36836b06040da50218d4e0a3a538c5e50bba1ca20dac16f07ee0d8c1f883fd036922d620f9198836b071c0eb88b514e206d245ad49318a906d60e381d7116a26544cc81b4916b0a9459594f117e60b7e33693ea836b071c0eb919705be1b946158c571756571438488b5048206d43539020836b0034004812905fa06d48dd8043009214a478487270f72150c9f65021ab92408404780251e12048427f811302761c9a810c0ed051e01bc73e80f31d1122d6a3f839b1ab63994962916b05190b7e81082a52b7905be16f9335116a05ba815c0250ffa0904ab64be1827e) (q (ReplayFast.packedGroup 6 0x2cdc1508b309ebf0a9c14d8b489eab4df43ea87dd10e2231c2d6932509a659da79cd69b264a2dbc74d8b9a976f4cf4791901685bf0a6c5de82df176d3abea4b854e954f09441278f548a3f2a9c28f8aa485033abc07e8f5f1eb63d747a38f390bea11441404d6f9c4235bc6a78e3f116e38f2b58d6b12d773ba407e8f50ad73134cb5bc66b15d15ad632491a2ad67182c30782f6ad63040cacfc1011ce912e62cb96952b3e12e277dd5cf15e93aee26b871d09b20a6c61e4eaf9d763bec76d8ed31d5e3bdab57c3630f155ab65be8d0b016e2bf2b55d1890e9d5aa609a870b20095a9e5618ad505322bf2b3ac0512ce95a963848b6a9cdb39b40808ec4ad470eec07783db2432529ab50c953054e2572b4fc3fd0f155a7654c866b15155a6e5c7866b16d15a661df86f30ec1529600780112b5244b4a525401a8022a86557866b154150069ec859f0b5221bc43888c9227650049af88911759500658f956516514f665978c012b2e2eba75ec59f28012f4e5fb866b17a53ad69ec8ebd03ee083475a4ebda7b23af40f98ec8ad2f39ec0808e770e6639b2b4ac59709694e7e2eb939ea037166c3418681246605da756d01b1d7607ac756501b840207d480d5081961e2ba45848acd0e22070c84056938b3212d2450c8a10a8d410e0c79042ad231fc417d568f8ae259f2b46c1290356014ab45c431001e17c24bcc97911c60a6446f4979854e0a844bc4fe785723f9ab44c5810b062cb2b43c5db0bd21a2a9c8c5d327215a16135826924460e5469b567d8fe259f2acec2e92b395a0e37e82f6ad0316042c1857f171959fe2c0857f161959f629282f30a4559ee9bc868a8a0f144c28342f18ae215d42928523025204841789167294559e626b8cfaacef2c1426b8d1ca8f351e4b3b82a9053e31dab3bcaf3053a2b2aa3ccaa5176a0a845ed5459825256129bfc3bb28f1410e0c88226a0534384880844b1dd140761dd9042a0270ce41f74eaf8bf24dfa753c04329c50b8e17194589d4b05e408941ed83da3abc75381f104123a92757c1ed042207ec7524ea79d4e07f480941ed9d5e40740f682051d49407683981ef1d913abe814901d03f23aba553c4d909a62a9ab3ac3bb0096013ca13412382461e04b22c5a30311573e56682991575570605b8b36ab4f1604a8e4ba3853631ea47ac8f5174556763f882eb0a51564e2c0857f1a1153e626c8d1ca98b0ef4a53d167294e0e6aa50c0f701f63ba2a41c685287f139ca1f52f38ae2131a7bdc6430e752e76a3f930a953744ec99248b7805203f443f45e5877a1794a30947e8e3b136426b8c828a3f135c5f342db8d4601ac012947309d60242091c3bd0d461d0c2d183e928ae459c09182db0a3e049c2ca88b722ae1c5c9ea967728f61c74ac384310a4a15d4267471dab0e156238bc1792941147e09183bd0e860fa48b386a328ae0adc38b871d073653a41de81272896165412c9157298a0bf2210c8450b590b6e4418123877a1d0c1f491670d460b6ca7a80f1282252d40919677290659e2091c6a305b603c4a5a941129ea515c1f483bd0f021d0c0068009024610840a3851f0e2a4bcc2678f7b052215c41ca81770dfa5672210c2b70642564a16dc421077a1d0c1f4916705b60adc1cd8a9b173a520e35194b52b4d2e7607494610bce528c5fc948295370adcac9835f11eb23d454d8ab105462a7247ac2a705420aa45ce45458f3e1ce216dc6a329e610841ac83e90d460ef43a1916705b652d49ea967b27aa1a8ca2b83bd001a002409181470a8a150c267857129f205da16dc3bd05b648cca2542db87d21a8ca2b83bd0e86459c3bc801105b623d438d87152cf944f61d083a5158123d638083bd0d4651ec538868b28c251fc394955d0d961344a2590750dca22ca16dc3e90e8644f416d48bf8106136422a42db87d2048c3519457077a1d0c538946128fe0e6c39482db2896168c932804b26225912210c3bd0e860fa48b386a328ae108415b839b117e03c4a088241296a0c84ac98bf8917f0ef43a183e908420adc35191670f02573c47a88bf0672564cae095a7ab4e4f52ae7c3bd0e860fa43519167261a16649aa91572b8305e4a4194a2917f1a8ca2b8421056e0ef43a183e922ce1e0447a88bf27aa0c84ac995a7ab4e2fe2ac9d5b923c522fe21083bd0e860fa415b839b0d46515c3808127289648cc02482fd0dca22cc26894d2910b167429944218d460ef43a183e922ce2214a7a80f1282252d42108339117d4f461a48ae488431a8c44280f1296a5044a7a83bd0e860fa48b38421117f59ec28fc0f10d46515c1de812326ee133c26685710d8a05dcae095cf009208c2210c6a3110a03c4a5a9411077a1d0c1f4916728ae1e041b5829104824084a4893d12b261084012851f117d564e3518781110a03c41b59457204252449e883e905220e5438083bd02460bf437284cd09a222ce4598736910b1a8ca7986a328ae0ef43a183e922ce1e0447a967527aa512c91988850e361c54ac9967d877a512c2ca907523721bf424285f0ab270fa43a1913d82460ef4a25859509f6012c8dc852b05b6564a459c8b30b592216b3a93d50f020fa444286a328ae0ef4538946128fe1ca4aae967f2cfa44f45d1cba315922adc14b8aa297472e8c60382a5176559fe3519457077a0fa4b3a93d514e25184a3f87292aba) (ReplayFast.packedGroup 6 0x1c5c9ec866b17412fd606a968117ea5b44043957897eb5a046b78bf5010a39dc10681569cef3a1c0798e7697eb31143358c248a13014c09185a30f164fb4184c6c309990b86b48852a85bf014c21285090246168c3c583b307fa060416f86b90d7a1a9c34f869b249e232c8d784c92d020354b3e8579090e08c41228fe728723ad4b588aa085bf168c0918053084a14243c583db030205fc1fe83b3296a4d54b4084cd09a21b1426785750ae215e424284872cfa459ca91823117ea1bf437a85f106120b8429282f508620e540048291028e54b416f42e1a2ce04a41708025073601d4147824497eb15d42b8967d046215e426684d12d02448ca5b8129052250e45fa82df9d6a0b7a284d3ed0df6164c34086c30d6a132c2ba85092245109602981230b461092891c5750ae2149a212c4eb27fe0ecc1ed95870d721a9c34f869b099211c42068579090e10948b382452245500627586b908e94ffe27593278f164fb435a84cca16342c44685247a7fe16aa8f7d27f10dd474e14d8c3aa103167c9845075854240ae1538c12a04721a48e981e0a037121c2644fe7a562078c1f0813f02fd3ce615d94249adf4d4c79c4bf582fe01d4a5a84cf0af212142438245294d1c5e9a98b27165a02e499343098d5e0914a1c401b8036003406942f185763f8a029c0530d6a4fb45fa83bb1d76131435e86b90246168c07480ef2b6a406c1ed8d6f27ae3f9c0e781791d6a0c24b448aa105e21644a4c9135085a1c5a178c17901d20eec75d82f104d606c438b96b12d8a156280dc5a30246014c35a901a9eab07ac1008eb89d77063cb604ead8b361d825facd6f00a61a9c35e86b90d6a048c9f685a30f160fd41d993ed014a03a4077817903022fd406a8fe7204608bc756828928723aec47e88e11eaa236a75dcebb1a9a03f46b65023ad02073c75a83090a3e0b7e16f8aa09fcf11d423885190a2e102c21394ef05f135be02986b50246168c9f6969e97eb13142c89499085a491c94d4bb7879e1a4a5d3d07524392e762bc84c68bcb16042bf8bf4836b16042c18a9681c70a6c5da4059877a512a029c17901e2179409185a301c601640da84d109ce13ac36185ad27da21c43c587d5076606042ac84fb0a9e014c11793d71d5a4f9415b8b9d174e23f49be88da974f16b443887d505362e9a5cec91b22522672029c1b509d6168c02c81230d864fb43c5855909ce0604b4083b309a2038c0bc817d01de03a407885e5176e3ad41848aa12d8a0b7c1788052836b492c0be81790bca03bc07880e3024651cc7568bb706123ad4365866300b203a45ce851f0b5a21c4424913b036a0ecc3c281812d022a8416f8053015a034469b9075072e1b9428391ef08f2126c5fa40539fce1c5c09481b100a6145c17d41b58b46048c0da4b9d82fa05e42f280ef01e2038c2d1812328e63ab45db83091d6a1b2c02c85530e4e18fc0da83b30f0a0604b408aa11ade408c815825d1739408e7f38717084e014a7f3c18f0326099a029c1290362014a6b7c0d51ade0b7e2d6886f10e223243ea913b05bd35be0819696836b1e2c0c483bf0df6537ca2540598b46048c071817902fa03bc07480f10bca06d426884e709d61b0c9f691410f160ecc0c085ad10de21c446487d52276016411793d71d5a03542f085e71ade468c140d461287101665db8eb506120164b4d82df05e209ac3f88280836b51cc07185e51d5a492c0da4eada0863ab411841b581c605e40be80ef01e217945db8eb508ea147c7ff40e382f203bc07885e50246168c36286bf28e64fb43c583b32496038c0da8fe72102410c3248717025206ac17a8227056e468a7f3c181076651cc0bc80e92046131c17885750af209ac7f381b12d45420684092a0836b176ca2c81b4a1034b949515023a8e603bc07480f10c8e192cad494a529dd038e2d181230d7e4fb43c5818107661b14a3980e90bca038c178826b031e06c438b42f181a206c48118d3681c7168c09186bf27da1e2c1d986c528e603bc07885e501c6410c32482f12346089c756c1ab0e2f561438b42f181e20adcad440e38d7e4fb42d181230f160604b4083b30d8a51cc0bc817d01de03a407885e5176e0c2484092f32b52131ca84839729de15d417880e300a2149c3728ead2801420618486bf27da5a042d181230f160ecc3628647283a1c9c06a96b129a65a745509081052e02ec56383451e7d5b5e27f8fe6adab160c2bf8a90ada7021c0ab4ba7936a2474a3289c085bf5a04b6982df174e2eb4a328b1c85bf5a0416f8f38ada70a9414f8c050cd6304ab5cd6d12d7259dab68cb070cd62b9ab65c4512185534e561866b1569507627d854729a651fc3925311875a50722f2c1230b460ff498894730bca5b2c0c456cf8f165b3634193ecad970eec0be83fd024e220c38b872b22cd4c461fe86c320374fb43c545e587fa048c2d1818928e605f41fe80f10bca5b2c1de944b0b2a049c1fe878b0e564fb437d91672b76406c37c92a100964c42b65c78b077a512c09393ed0df6406c0258528ab07560c105820f1bf55b2620785eb0bc21c942a356c7a25221c2b62c40f0bd61784392854ead870e8c0b456bdad7a434422290ecad83064c13456bf88863b6ab5ec44b08a242f2b4dca9d155e55945545677961e134c5834fff9dd23ffc0a690a0a92f0a846054f5f9ebe))) (q (ReplayFast.packedGroup 6 0x7a441387ab039a0c0490985790e8a15cc3a185772dee1cb431c817923695bde297843b02f2360ab7ac21f2dea05e46bf56f583d24514413921702f2363ab79cd7d042a45148f584391bc15bc62a187229afb08548a2882702f25bc46f080631af95bc690980691b055b866fa80691bb94a963998df8a28b221c10f8215044607a4b708dfb1bce388c9528223042a07a410f88872dc2379c71191450446393c71182151bce07a43a2874304f2392c8ee830122d55bb63a38745031e102c30d85f0add3229439a8e54adc35b84b7496ef2dda37d46ee8df30bf2229c6fb84c3238e35fab77c6250c4e3782b76c8a52412383cb75c6b51c355ba63a38745031e102c30d85f10c725b8cb73cdf91c06145c3978e00adc71cd4b7196e58e663912b71c5170e663982b70d6e11bea389c0f387351c0e38a428b8e20adc31894b708dff114a1cd47298e5b2dc6384428b8e40adc717e44538e350d86397ab70c62503ce19142fb96e10f76377ab70c7bb1bda145c6f256dfadbe360c6be939d1b155b7e8f58827242637ac8268de09b0f37949098d86adbb388c70684451aa15b6e2fc85f71c25415e31881eb20ae21f49e2478787721e1a049c06f0432024a901c1f700d2480ab6cc06103ee09dc9014f2d84a23cb2b6ac06f0086085404956d18c6618ec11556cf888212342ff8439000247b2901c62724050c8e1ca8322ad83127cae54fe3879e16047f156bf8d0a1b328dbc47f236d4ec601785ff25b51ede23393b08b8701b4955410dad8243ca04dc04123c900ce019824f01361ed43db85c30fca04323dad05701361ed43f652a7860240ba7edd6bf21e51a5616382c91fb5072e13d81f30c56072c9538694ad833bf422290d4a40301a413c87ab24020aaab5fd0d508824422b58c301104e40ba0b8c02903ea05c2b51c05b03ea0222908c63124212266249803511324c7ab4ed1eb08795a5eb4b8768ad3701bc9555697919a5a463ea9294ad1f164425d568da9ee4c22b44c59f21624c22b42c58b0a45576e2ba85710a4556d60958528a48f167c923500b876a402aad4c3b90eb51e1e3c3875ca27f162c2a8913ea84f0eec0d29426ab0f16242d291891121503643887d52276507c9d580ad2bb5477e15995e69fc70e94a078ebd10e221ec89d87a32a3a1cc41f74dcd915a547215dc2bb0d3a50323afc5af07dd09261dc878529f906d60da84e72da906d6b6a81b50d0206d42c18249151a0ee4b6a87850ebd09260da96d50b063734542829905462a1c5418681049219241fc4dcdadaa11fc0da87410afa1f1c34491de8b5f108441244b98b5a127cb0b42499fc65b540da86810b0615f446d88d70b5e092428b910327da2a1481282c584a20372124c2c50b065b542be81b511b6235c34085af085a10ac9f68a891fc654443e38759073a0ee46e68a8509721de454680dd1532092438387091526501454551cda39a16b2124c3cf069a158c2b0855b04910b162c196d50afa06d446d88d70d0216bc216842b27da2a247f185630ac2156c2ba848123ae17c4a8887c70eb20e241ce83b91b9a2a143bc86e3151a037454c8701069a0f3c124d309119a233c3cf8737058a09222d7d695097a16bc2ba848323ae14ac3e387b09fc7561c268858311ae236c0da96d50afa3f8c925558789a25b5423f95858d3e131a7f1c47f0e821a0434d92d923ae10aca88942507121b747f1554f873e5852a96c59d0b51548e1d48166a70701cc9c154df8e0e14ea811d56b2045534e1ea8ebc87e70d841f941658b0e0592785c1f71e1552ae2c094aa8c0b00dc302536f87524dba99cc0eb2671443e9b8910ea4530f4c91441078882041a45cc0691171529e1e98c68a2730e8c89c54a58c16553aa50c3cf07aa2eca8f7c59f23de16a2a2cc3cf079a0f2c63a544b9da6113477b541da2760ebc3a754018b02160c4a553ff875a05a29ecd37d184544e6aac8168a12321bc4648e9a9fcf145c17c4f39a2de4c92743d129283e0e5489c4e85a64a2ada733cc5928ca2d0a6b7c0f701e603ec7394bf5820604047334aa1802600240674425809610c216fc3591545014e02981230b460b7c21286b50d7a3a1474396cd17ea0eec75d878b07b605fc0c08559249e1324550840d090e35ba743ce85084a1af435c86b505be014c09185a32d9a1e2c1fe84c908e2103428b851907763aec9fb82f903663ce2742c4250d7a1ad416f80530246168c7438fe72d9a1e2c0c0924f119646bcb3e8aa08e2f528438b81031d093f9e16f81230b462fd2743d401084939de76084431d852e868488445213519862f8823f0cc1109602982df0246168c2128ba117ea4d54a5a83bb099e133424386c31d765b343c583db02fe060455085591adf06c49b64bf587fa5b3a5d0c42500a64d5416f81230b465b343c583fd030213343618aa1099e15d4b474aa187765a1238bd4a11f35142676996bf1ded1096029958685bf014c09185a3084a0b7c28486b527da1a6c35386bd0f160ecc1ed83fd02fe156492784c9081a15e4243916726da0914094947f0e2e1bf4a1247178aea15c4170450980a64d54a5a82df084a048c2d1850907661e141ed83fd02fe0604096968101aa1564a0284fb099e133423c85710af2121c26886c522ce4db42d6812910de21c443988c90faa44ec3e682e10dca145cb468bf51542) (q (ReplayFast.packedGroup 6 0x1ccc6d64d8d8e8a1d04b3548b780e2084c45b87351be522de0f4844b0d2f189402e91d0860b112c31293a0817f1d143a1863d0e4501c610a81e9017e01c46a283051bbe1144b7792091112463403880bf042a351418297171bbd12ce444918d2e2d0c160388de100e207a418280bf042a35146f284598c3612cc6f1845908324eec6b288b71bd112ce2588ded0bee112c02e88a70206223c9338089005614646cc40718966221c4138215060a01c405f81e90962355c3978d590d2e0c0419092571a811a5e3a2874322d6352c8188d54896708541828071017e189c0f487410e8612cc6a484b11aae17dc3228d4f1ab647dc6a685b92d5e1fda259c21500e202fc31384b30886352a259c1e9241101c605f80710966112c02d927c896738840388827110e02fc3138305044207a4258869700a25bb42598d870fee11649ca83630fe2451431c8e290e5e38aa6c3ce1f08a6191234bc305096201c43f5918d017e5b6cb8a8e0680e302fc0f48071087e114c228844b1c42361c0d58e071c3e1fc402d8573272a1a5c90987ab1c4e4a6c6c14d879c3e381c3fbd0250f6b01441cc838d2e0112ce2fb8e2880e30c143a287411b1a02fc03884b30f6a01c44438f831c0d1ed605f8071096622248c696db257d12ceb6d81e9277d12c63a287411b1901c602d80bf0c4e0c140f487ab0f6a12c471a810300e20bac1748e5b1b5217dc01581718c8a1fdcb51407180b61eac9098d8b0c4e073418087431b0e39747138d8f02e235d49e98e53275a221c8f59211026a36f403884b29b1f1e9c8f592cb2421361e02d87ab0e8a1d043978d868967016c9e9809f1ca646ec9d6810b111e36a4933802b011112c63da80bf24265bb40f4862700b6073418287450e8218e4720904f02e2363c25893ad0e5e12cc6e093d32cd635da6e0c7450e8259ac72a44b38c361d1c3a082eb034a39546bb84b30d1512c605f830500b612c47204d8f80b605c46c78e391af2040c044802b1b5a0ba49e98055275a221c8f59211026a05e46e04e41adda18e43a287411c561cbc7148d8d85d659aa3dac1e900b61eac05f92130f6a221c6c68e410986360a720c0bf00b612c43da4d8d9f06389a3dac1e900b61eacb768051017e0c1411093ad0f6a18e472993951c81361eb358e5a8f6b4eb49098d870f6a1adc02a4d878c7e5bb23dac72f2dda18fc2618d8d0a2e361a270c3fd0e5502fe3da8305044208546a88de700b607a43a28743238e38c4081970b09c2392c71191dd017e0c040178029005645ac7068d711b4a393c04f830b1f4e36ea270c7410e8618ac13c87ab25c61fb41f5885309c2168c3c58e50ae170c1411081e91bce1ed48e3926d8af213228e3ce230f76471c9368e4a8f6b0c1411082152dba10fc1828221042a35446f3805b03d2186cb7687f10c3e122471184491c7a38c428c8419277635c4b888e4904a603f43da8d892632130c72557018d2e4e5413656f98f76392a936c4c31b1147663a287430e461c94297830123b10c161828215045d485e10a81e901125b740a79049ae0238f2182c64906093e063838e6493ff16fc71749f7adee38b2182c18f0c1e3e04b8689ff042a1d1c3a296ed0be24124703802f060a1fbe2278e1f0d8a38b2182c1e90e8a1d0c18287230a863882182cde100b60e4c1cb832f1c564b2418287ef13ee499c0448e210206119470f504987260e5c8248445242e0cbc327834913ed485e824844503d21d143a187230e4a14bc2a183011bca47668ec9210a09307a43a287431bbe18c48248e150e461c94297854306025bd4817926d273141266ef863103d20e4c1cb870125920c1419787ef107a1d0c507805d0e0e386c21d84490d8a38227c0d70b2e1a27fc10a8d511a964124b768f811a9141266a2863100d207a41cc83930e860e5c31a8633065e35641468d55242e0c1413c87ef2df220f48244f818822352c6a287450e865c746ac8f812de25bd27c0c63100d207a43a287430e463e04392571d9a9635140f4830523ba352c2208d4d2e371b146ad57198896017425857178bf25c5622892beae27053c6d15711805200ac6b0570f8e6638aab86d70d1be65bb4b8586491bf55c3610a822f042a351c6fa84451bba07a4b8687bb1bfd5c3635c8e04ae170854320822eae13124c8f65707829a36eab82c44b08a2381ab81d1eb10b95c0628c8da4adff05346a856fd9c7a112c6a749ff842a08bc32489feadf70e641c9828d0e863784713830504f25be6637870718e95bde70d84451ab527fe0c7839707260cb410a822f0c1e5bcc3a387452dda17c411785770a9e0e5c1c9832d0c9e5bdcb7c89ff1ab238ac2228e1493ff1d0c4ff8305061636cab7ccd451bc211146ef49ff941e1c1c4ff56f78aee153c1cb8393065a1d0c4fb8a3d14961c447018def06063702b7acd4f1c42111470556f38e8a1d0cab356e59c161134717565b8e8615dc2a48726a36b38143998e64a28b13cc39586c89b6336c4223844d1c0d36c670f84431c1135f6b728df88e5b10641364215842a1cb421f965a8e5b0e4c0218215087e4a640bf421584461cb4711872d0446451410a8f831bcd1cb68a291eb104e087c0f4872d1afa36c47be8db69b63189c8238f7d1be935f610a872d228a47ac6d896ef1bc2019c21c472d842a5bbc8a288271afa5bcc90996f523d6) (ReplayFast.packedGroup 6 0x106e2ea80711a822224443918d104e47ac6e0841b1c02384c3868db31aae47846df886d238e37b26d9c6252089106e8f585d508e61fbc038818f0c320a1c20d8db31c2a37cc6ce8e0308ce053c6a44e03a3d61d1c3a289650be218f47be8dde9b671fbc6d1d2db000221726a0cdc10c4a17543f78da30c8a106e03882870c4a175423987ef1a82380c6f98d9b00724b6c41591eb22f6106c05f8db30a5e019c21d517b8c4a1fbc03883930e860e5cb708ddd087607f42978d471e5f1c9c8f0832c9a8301c410881fb1a7e3dcc6a24d3f80e20a1c7978d591a7e106c0a58d409e5f01c48e34da38fde3804322870d842207ec6ab92791bd917562ea84730e1a368c732470d8e1a1752423c8471c1939163a287430c7a0c7c392470d8e1a368e2dc84e08e1b12c42b985770e1a14aa423d281105647ac423863d1efa379a423c7450e861c8c392852f063e48446f3470d88d21fbc03891a505d2174c1b4831f1ee61c346a88de703ea4762386cd5b1be207f48ec45d588e61fbc03887450e8615dc7058e450962390c2ea8da3234a174c391921f0e4917563a285770e8622bc7978de488e711a438688470baa485c23945d5908e1c3423484b108ce175410a8d508bab1c34933862d08d21fbc0389257234a17cc2ea905122f5175603891a50be61fbc2ea8dbb24e621da2eac4b11c9a01c48d285d305d2175493e8de710560da4413830103ea40ba92bc70d096247762b985770a5547460068009063a051a423c70d08d247444239256a2f71fbc1078644908f211c23491dd00e2478425885730aee45ec8d2852aa2f717e43f780710ba618542ea872f1aae39546f692bf22f64eb2423c46923ba01c48f084b10c5a10142b985771c9a354430186d524fa20ac29591a50ba618542ea8e491bce06343c78655108e392a93ec6030fde4afa8eec7010aee153c8ee92a11ca1477638085770a9e4a848ee51d188d2474471e470d88d21c349528e3c8e1b11a494d870d108f1af4728470da53611a40389267255a0c1c8f08d510fde392c72886c31c9217fc93e865509d62584964862d080a1c34423883d20894b262ff862d273249ce9398836860f37ec3808393072e15dc6dd854f066214c41838bd4a4fb1d0c93e52ad88d237ec038958303e6471c6f3529ba4ce11a494d87331c0a37fe2fc87ef0d7a560c6ff939d08ce5b546ee529b8c5a1fbc0389209110e47ac43b87331b6647848228d46a4fb13ac5f7527988ce5b52933c46924af0ca470652178ae615dc04c8522a3c3010c2338334a3bb1c0482484b12369469602691a4a3a31cbc6e0cdc11c85471e0218467255945162338094a09339447f3c72f1cc511a623484651b8215dc2b985229f4f07e49644dc180e20a1cac44da99c2a01542498d7888d311a46d480710c1e1aec3f7874707321d141c9818f0d8a37044b285f10c6e0a344fb8df09b831b146e086371cc307d46f84dc18c1e1fbc3a38745031e17c404088f69b531aec3628e5e93ef09e45da446980e25c6c2348ea70d7655fa3f7c43f1b5237044fb87f10fde398436296f69cc3398422484451c1139866a684411a911fbe6d4843f13ee1fc46e08d4b0fde381a72dc0710af215cc73049f780e215e42b98e5b13ee398625b93b7096927de6d48e5b2dea27dc6e08071009a577c1cb925f050e48d41c685bb03121b14aca4e5b93ee37046d485191cc212ac72d4e619cc238824fbcdc10c1e10fc038838d0ae61d043a183970aee19443198e5b276e57844fb92050d9a3e9c29382f90b7a5a7a7d3cdc1087e01c430786510c6618d431b8da907260e5c2bb82eb0a2e0cbc2a38e611c565bec6fa4e619a9e112471749f79b8201c472d93b71b5215e42b984b50d8a27da72dc0710af215cc72d8f31096e1b0425d4e5b87320e349f94dc19b8236a4b6e8d511c461124b7e87b51c613906b828d4b088635226e0cda91b7a37046a584431a9e1ed46a44dc19b5236f4228844b1c0e1ed47104dbda3ee35342258e1e9b5310fc03880968f6b01c43da8f309b27388c70684411c6135fe7058e21088238ba0dbc07107320e340db81bd0c2a09b2194c7330e5e37cc2588e1285e7383c3618e1a842b1cbc6ab42138d7a38b2038c07106520bcc10a82131bea053c710851b1b3d1fde01791e086530ca41798071042637d439a8e2886530bcc03882171c45085617982151a950bce10a83291a9e0ca410a87f71a9235fc03882171aa218941098d4703d21d143a087351aae59ac179923d1a7d1fde03887470af21d14205861b241a131c0388213071a0e5c3fb4d7f80e2085c10a83291aa2084c1c68397088647dc6a48d4d0fee353a45bc5191fcd0ca60388213042e08541c68397116e0ca422496dd1c7a38c43fbc5170a320be43fb432980e2085c45b805d1afe0ca441f87ad1b2600ac82443299afe5bb430f83289aff01c410b88b700ba38340178d7f1b2701c410b82131bf6485c07b8d8d829a36240bc8dba9aff01743d391eb1afe4ba47274d7f80ba02fc2979278916f01c445b96ed0c7a5b8c03888b72dda18f410996e6916f112c312805d00e2084c0f488b71b2637cc7008d8d03560694904802f1112223c8c69267277a022424480fd01ee359c9198d7e9b2722dc0388d931c8605346df87331cc236662a180be9b2701c46c682f3029e05346d18d930836)))) (q (q (ReplayFast.packedGroup 6 0x37a40fa92fd1aa500d60db8071006a123424784171c924edc6b84035837607e403882ff006a4edc6b88305082a357a01ac1bb036e00143f78071082e39240018d89039e379c0fa80351aa1000e2ff806301f613740838851109e000c44a918d23d64c84b6780e10b960a5c3384417837607e42bc84c9082b001403881cf082a083c01a8d44882b07dc00243058af24eba17fc2ff036e0c140dd81f91cb61fbc03881010da240fc0568399071a09b43a287431c9236242ff870d04a6073c4158c4d1bce47ac908852f0e0e3aac72742ff83761ad40fc86150376001403882ff1be207d46f8800503ee354400287ef00e207dc0f98dfb0132469472690491b4a211c727430580c603d479242ff8af20ca20dbc1b7037707e45ce41b7837601c40db8e0d0c1e1d143a38633039e377c90a800503ea3ca46a441bb83f249b20dbc00500e2083410781f71be635246ef806f0f720c1201ac06b1e5100160fc8e5b0fde01c400281bb1b3a0a1c01a8e0d0c4a5b6c0db8d690c8a221c8f582ff24de360217fc06310b906de056803500e200140dd8d9d050e01340db82e91be6384c39a8e0c837707e400281bb1c1e5bac5ce41bb822a07e40028e5b0fde01c43a387450e821d0c0c78663006a383431285f50c8a221c0dd89650d961054701920d1c2a0bfc6ef44158ae615dc9c54329839e13220ddc035000a38340dd83058652385217fd1eb104e10140c6902f24221c3c388878f180219945fb41bb83f200d423686630e8a1b449e386ca806b00140fc803481bf18cc5ce40359c361ae45ce400583f2396c3f780710e8e1d140c7800501be183c2ea80df0c1e00142ff8035007204540fc87ef00e206ecac492db096220ac6fb91eb029e3534021846b066a4b946dc88771c7106ee08a91dc81bf00d408a85730aee4e2c01a87ef01be00142ff8035007207e472d87ef00e21d140c78e31091a2f9c4b391ed08e220bc02188970376091c97594251c95001601a81f90fde0014719847301be38c2002c035022a562401a811503f2396c3f785730aee14ac06f818f0e8a15e43a380710fde1864002855312ca56142f840058962186403887470af21d141c98743072e001438082ff12d22fec3848bd5065e483426342ff8e021d1c3a283930e860e5c383870b12ee2f6419782f3a41a2e72002c6190fde01c43a3874105e64edc345824705fe35e4080800485ff1d143a1928f017e1c8c6f386392df10bce3a18e49251e015206fc625247900d60fc8e5b0fde01c42b987430aee0bcc143852305fe0c1401a848f17ce259c5fb84170aa620ac5f888270e0e1a5c20a862501bd1a5e3a38745031e183c34b44158e86393c05f8727254e379a182c2ff00e20bcc14385770ae6148c0fc8e5b0fde1d143a1830510da228c331848d17ce2fdc20a8553231a2fc44448707275239447278eab0d95228e0388287060a21b43f788a3234a185472488a71112221c8c691eb1b45228e038828711460c1445293b71ace1cd46b848a59bfa1cd472448a380e239549db8d7690db17e43018e4c860b01c4143886d114a0c1445193b70c063952452c071072611ac82995392555228e3f78071060a4edc6a9805d005e4afc081920690db183c3f780710e8e1d140c785d5891a21b217fc07105e60a1c2bb85730a4601340fc8e5b0fde0e5c0c78e370c061754718860f24be577c23992351c66228c2498d6d05fe353402e802f257e20cc3d6808901ee2e9c6c248a38e8e1d14436cbe712ce1a5e32385f08bab0bcc0fc8e5b0baa38cc3128071050e38dc301804d0fde1914444918d257e1c344368d4c8bab1fbc2ea86971a990bfe2ea8071050e01343f788a305fe38c2451cdf71c6638dc30186252dd222248c6870d10db35b4047801325811c3601a97088bab01c41438e370c0611cc71885d51c6a1ad471d45d58fde01c49ce8de300de3ca2239c6bf1c75106e3dd8e52860b1fbc69e8d73005e1acc08193a51ae90bce0fc8da10836396c3f780710ae615dc2959589060a12c46d282f31b35106e038848d091e369c9db8d60860b1d0c5f38bf70aa62fc494787071b590bce31282f301be3582179c5f90fde01c49db8da7091a4bfc45241f98baa0bcc0fc83050e6a37e2182c41b08ce0bcc0fc85d508d21fbc2fb86252b0619144438735060a351a20dc7430e8201c43f7840509a211cc17981f90c4a106c2dc870d0baa11a439a8dff1be51c362fb896117da2fbc5f585810b3e16944378871119244ec3b4876506de1d4432a8645299e222220dc1f905e6175439a8e0483f311cc2348e4f1c7a1754038874507261d0c1cb81f90ba61c8c39285431b760cb420d91c71aa1106e0a68dfa83f311cc2348e4f0baa37ec71e82f300e21d1c3a2841b009a07e431e8d99242a36ec8a296fe83f337ec3f780711bce07e47b98d5083f307e48ec86391c96228c6c6441b8dca4772179c5d508e611a43f7807107261d0c1cb82f31c1a38f46fd8e4d1c9e0a1c6d28039083639242ff92db105647ac386886d1bce07e49088d510a5e3cba436c14f1a7d1c3617984690baa38f472687410e8a11cc727841b1c9259ac03882871c1a1fbc6d280390bfe4b6c41787fb105647ac1c683971ca216e439586bd07d6392c44c904d1ae2362491b8247055609cc13c956b1bcd106e3618e5085e7106c2fc85f505e5) (q (ReplayFast.packedGroup 6 0x116e2db915685b7102c16d846908b50b6e268840b08de11cc25884d10bde008c008840d003e0b6c26444b1a6f6050cb6444738b3e1674268840d27c629ba22dc5890b510ca61d887d5227654cca0f425f8652116c52088f708e6134426b825f147112a61ea876a88e7116c52085ad0652102c234c87108c71f5489d944d2529117e247848d246111768b793aa88b70ca420bc40b081e162c20b852508b31b9408a8a76882f102c207968486530ec40b08011003e0ca451c841711ee034405b93dd0faa1f7443888c7280e4eac52085bd08163d2424685bb1eb110de3a191568837102c20787d522764a5444881150dca14aa20bc3291472106c1d88589147a154452084170b51106e206841b08b228f42a88a410b3e10da22cc40d0b4210de9f18a4a88370ca451c841b09a20ec42d6841790e21f549ee88f686530ca420b85bb148216742cf8a3d14961d0c9e74417860a1634520859f14961a8c9254329882e13442dd83291481106e2dd8a40882f162420583050b1a2904a0685a8882b16e42d882ac8653102c2d6958710e21b943ea913b252a507c9d58115015a0c6e331925a860b10342059135096e0bfe33182f3815a48c2156c40b050f386c8ab425f881a102c20785910a46526425b86e50cc602b48cc4215807e523a109c31b253d084632b865b052107e602e802d0fc105c6ac786508133123c8c140718bfe1c3201ac253263100a62fd8203114d00162c78786800700a40028e2f00e2000c798817100e200d4143802900063de41758df901321fc20b8c399071a12ac254826c81331174b898d4e806b01c40018029006a186c8d285730aee149a01ac0291bf2000c01a845b005201440148e3c80a31cd4721403580e2000c1c6861b1e620e649dd872c805300a403880031ef20e341cb88b68053037c0028e3b0f6a000a002c00300e201442bc84d1000a00d42308028806b000cb76803509a218e45ce4089876245749d54035806a35f400280030c3601c42b98577013205c201ac005000600d423184611c7900d62688003000a01c4028857900534ed404a400583f2000c30d8071011200a48d280350422000cb76861f0fde01c47128e231b3e4edc3198637005635ac71380051bc1084601a80710006186c01491a51ef20bac04481f909a25bb430f8f31048e102c3f787470e8a38947148d9f276e17dc0158d6b0206083c0838d871bc2222c90687fb1c4e0ab49c2814904e6360c6db831d267900d60448d4a805302246a5808900065bb401486370c7a388cb878df48053040c044807100063cc412396ed0052388c6fa8de10c66082c02d93191c4d00a604481f900065bb430f87ef00e238949db8d6b1bea378401480350e6609e471586391c4d022626887470006102c3a2861b05e6022206fc5bd09c102263f780032dda022406f810303f2187c03882130c6618e47248de7276e07d410891fc8427040c02e80032dda187c3f782131bce10e441c885309ba12246f2845f0fe1084e08181f900065bb403887ef03ea1eec7298e4b276e18d412f8e5d005222e206fc4d101be3542044c7ef042602246a28d5503ee1eea044c64100065bb431f81f900e21fbc3a1805d041e085417f8103011200a412f93b708350bfe3d396b11b1d097e3dd8d74842b07e40388de91bd64edc81c8d648427000cb7686390426083c10a8def1bca11643998ddc842b000cb76863903f2097c02e87ef02060854b51425f8c82000c30d8071005608449db80551b4e1ccc8d28dfc842b1fbc82742118006186c03880292e224694108421380065bb431c80711ef235643998d4705d608520fcc66303f108466b88d790e66359a0fcc00309a25bb406f800309a2186c2058745031e509436541bb80b607d498c4171a34a149a083c1fd0c4e040c0b8400584f200d2001c1bb00f200142688e5b00061fbc0388e07020e388c23881f91c4a4edc6b5848f041e2f9a0fcc0031c0e041c71185f9000a13440dd807908e2100c72d87ef00e215e43a0848d0fee347451a8be7105608440fe8df51bc212c41948e291c4e195431095c2820f06ec0018e07005e00143f781f91c4a17fc24691ed105e225c083824725d6084c71341078006381c00281f91c4a12340dd802f0fde17fc8f6882b104e183c20180710e8e1d140c7825f206e00442f886350c6e041c7158de11c523e9c1758df484271ae471641f980061afc71641bb800601c46a58043011e00142688579276906de955852a81c3124412992ea800b0384002800308d2388a083c61f0c6618d431b8e271c56378432a86d5031a1e3a070c0e1000a000c1098e2681c30014070868d0bea000c3f78e07113235ac08381e71112221c8c681b72762352a0dbc00301c217d43f78071036e1edc71041b780d601bcb6f4107800603843f785f51c0e22646b5807103ee083c6f0852d1a9503860018e250d8638b201ac1f501fa016c21b40059c3e000e00181f9000a00d471880e11c6e083c10681f71a9a37dc6f192c523f10386107820d1a9a02646fb403583f22e7400181f90c1e001403887470e8a063c31985f100221d1c3a28633242a15e426481cf1bc607d40478d4c800706dc00281f90fde01c43a38745031e06ec01a860f0c6648542f88011206e1acc1cc838d0d7209b4070848d000636440e78e6125fa356a070d26d039e) (ReplayFast.packedGroup 6 0x25bcb0283ff14060b0419c82b307a60e6caa69670908f0ee441589e302c21ee42ec80230022007c0f481bd0492295c41c899901ae066405d812b1e2d20e634193cc9067001c3c28a74905f1df420a482b858611a23dcc1150f72165408a85d90bd6102c207890702de14ac3cc86fe8f4f0f3c3d347b9928a046c3dc89e2904f0f140bb47fb86ba3f723dcc7b908291fde1d987328fdf0efc17c47e19cee112c228908a8f73102c20786fb0f6b164c29547a7873e584cb0b47998e82166c8ab4787a2b6059a399c2b706ba0be2396c3a528791c3e2ea937c80cb01942ab845e8e1b0f3c75e46978b32195606684ba8c7f135c2d5462b825a05240bf80db020914b6353869307aa26ba070c58b01c213d4296461b881a102c9a5452d8a5a51cc35c85c08bef001c4a845b18b1e1dec2e0452d88160384274846c8a13000c6e98e491ca63e246b940e1821a03840c28a1481c314242df8e4701c11426086840d099223dc0bc9411054226c222fca45000e24ca22dc3d923e910560038a74855b09449e2425f84a2415a086c011087e0064048810c8377093c7ae410d8376102c12f96bd0d8a0432143c7eb0f55097e0dd82870d8a097a143c40b0219097e20585088397001c49c40e1881a103c07041bb881606ec7698edb08823ba20ddc40b0376112422790bc8377102c861844521c104ce1a083a52d8216b2003c00700620196032840d081e04cc20a85bd0b661104716857a826704cc2058d7f09a2097a099c40d0816103c22d8fdb01c316d42bd4065881a102c20782ad09a201947ed85b71afe15ea032c40b0b7a16cc14340318bee07a400381610c3600c4227845f088211340dd8ee71dba1ae435f8ee11dbe17fc0328ea9007609448f3946f25d501962ff8655089e11342208edd1a9607a400c80111efe088475b934f0c56019474080e11126209c82381791d390386008801f01c24bac7388247019d019603081ca8063186c03285f7006204cc056941f0fba231c296430588a23ea2099c0650bee001c2f385e10bb217ac18281330fba231c9d593250cc6124ca588f4b088a110c1358e7304463d4a099c065060a0ec42d8403183d2102c2d688710faa44ec0999295283e22449d58031015a180c33184bd083a20cc3cc81a101ba57444eb81a5131e50ac47e461b8bee07a40328007087e0064008840b0c3642ec8678e0909623b4402e844b218a1ae435f90c9218e18fc2d688710faa507c05680fd006a094c83c945511c118fe3a485d90bd6102c483846902de1bb437f90ca8c37001c21f840b0c7e186c85f845309623b3a32dc591096d186e205863f0c36430231fc007087e102c224863f09623b5a31fc007088e112421f840b0c3612c476a461b80ca1ae4a3945f7800e10fc00c8011012a0194003861b087e17842ec840b0c7e3b4476c84430bed18fe21f85e10bb218fc220844d0ca23b7231fc43f0bc217642058ecf088e194476a461b80ca001c21f85e10bb2102c31f861b10e216b4227844908a6194485f461b800e102c3ea913b0c36507c9d580ad0cc612f404389668c7f001c043896e8c37001c21f85e10bb2102c19481332176112c2fbc65126a10196032840088c70eec0d2951f22b1117622e929486370adc1dd9302837710fc25840859e724df2032c4d1081601942d688710faa44ec94a941f11224eac08a80ad0dca0c6a032c01102c2007c0688007087e13442c485e10bb206ec2fb861b11fa50ac4c785ad10e244ec9d588290962198c23180532a1e19444b3808500c9186e09985ca8bef13442ea41bb89a206ec2e5441b89c251920ddc007087e1f5420d8573096206ec9b78462896300640088090837744ec9d587d5283e001c00c80110816014c8608ed70896435c35d90dd04a603f447081bb24ba3dfc83d446391d651944eb44178d4e03c4a5a44158b7616f42d98e3b22ad097e4ff8e46800f097c0038557082d001e0038401abae11a216dc3b3056e0d74894407185665952003c2db0b5a01c4003825f081621c43ea913b283e4eac056866328a501c620a807110e204ce3ea913b283e124c9d5407185b616b201cc4b114dd001e16d85ad082a097c2c4840b10e221cc3ea913b0f9a4a54a0f8891275600e403886e50cc6118c4158553105229444eb88fd252a045ca0f80ad022a2354200942b015e263c003942700f604ccabc89668beb159c2d544e1816e395a20ac2db055a105427088910843108446245ef8d72131a270c4e128e60b6c20584e1219e097c2f590c30aa63aac35c90cd0e5e43122eac7d50b9721c42d644e189d6097a156c4e10b7e16d415644e18816433c704845a882b10542c487490bb217ac205890708d205bc41486ff118a14a43d081152529105616d87490bb217ac20a890708d205bc37686ff02c2008c008840b023604ac7e3441588161054239c5bd219d0b6e12f84e108e60b6c268830485b70b6c23983b10aae14b446287a10b634f74483452d8b1220a4234447385b61624296832908e514b616d85890a5a11ce43884728a5b0b6c268858908161f5489d941f275602b433184bd08e621bc2a9841b11922944979868d10ca1a8c53044738aa611ca270c55705b50c1652b8591060911ce23985a889bb0f3c1f742db85b6102c0b087490bb2008c00885eb082e241c0b786ff2b6911a6483816f13c5))) (q (ReplayFast.packedGroup 6 0x7c2d980d111b623844a585e70bb21a2c48d866d017235cc8ab48e1a2ae0e341cc88d58006099a452c019004603842d9874122ad20be4b389730cda25523f0c0b70a5b0f3c1ac9138806303842dd80e11ada16cc8ab4019803200c4296857f105e286a296c52d0033060435387e1003200c434681bd0d2623841ea89c10302001c48e452d8fc214b400c482f8fc20064346859f079e47343b547e18d1a00643f0803111fa1a9c47283d50afe47ba3f0c03109ae1a9c4da87e10542286a3f0c1810d1a006426b80310d4e26d41ea81bd23dd0066402803114c215fc417840b11aa28cc45288ef0f0a1ae435a8a8108da11c448984d7000e254435389c70536268c00c87e113d900661db80190022023c9fc81a506c645d4499c51b05e923be402803114c223bc40288d5006220bc008801f12663d640688161128924ce402891311aa28cc0188a61016e24ca452c82f100a292c0188a6109a612c420588a50d72433c87584451de923be26b891291ab1a9c40288ee905f201441788d514661a9c477c9c70542244a46ac82f00621af435b896509a214b63468bb70a5920be41780310d7a1adc4b286bb09a2201434687fb11aa167c34985ab06de0f4c43889fd0faa060447793dd125123563fd83b30bc2006400883db03020ffc2fb83632b5225dc04792d512260bac040952a8ff70ecc3fd482f80621af435b880511aa0fac4bf882f1502001c4a2497f91aa0604346803109a21af435b89650d26167c2d588710faa0f54353846892df050c2a7482f94c21764008801f21b220bc06b8951037e268c05d8f6912d3094479a49658eb643640de48d58d6e1af42688031100a1a342d688710faa44ec4b288d521b220bc0de87ff210e2edc4a84965943628cc4e8857f0b3e506c414892f21b228b24b0d06b03ee407a46ac3eb09a200c4402868d0eb623541d28bb713da0d2c2d783ef079a1a9c4e34945946624ce0c08950914717549b7482b837e08c23dac59f0bd500c60188489081a102c41588a30b32139cb4984b70d6a433c875910d0f6a18942fc893301ba4edc0f492091f0a221c0009702905725142cb86bd1055251601888050d1a103420585f70b3e139c4a285830d2616ac1b788710faa05a4056865a928b139c40285f70b3e00c4346840d0816252c2c086930b560dbc438913b0ea2198ca4c49239dae248c77349338bf200ec1018f848063103420584d1293213442cb86630d0a00c4499818112c225144ce890d054e28b24a2c581128a1d424b0c4d10b2e198c34280311266060440288bb119225844d18a33053253c44e349618d1a167c3b583cf07aa1a9c4d74945874a0ebc4c34933900a1a344a8894b1236167c2c083af0d4e1d4448e88bb07aa49fa018c68509a2165c2d18031100a2a044ce859f26be2432491c4431e01241e206840b2d1d0ab67c187df055923de00182688f6b102c86790eb0886443205ec40d0816103c05e85070f6923ae72096dc91c31d042c991568bef17dc54048d5945a2edc54048b980060e641c68268916f160c2f548a5881622949a88443114f112c76848a5881642ec18290e29147103420586bb0d665a4a44cc5a7112b213443a4805900a1d0ca6a488b869a1bb43808dcc90ef049c295486d893e0fba428c90d26c62672427c1232a01211e3bc9534905f0f0c341963490574f84b06461b89a215f430d81bc900b078c1f596448fff275c4bf937d124511a648e936f1349078e351940903c6139c50d857f08d24fec3bc8123145a27443f0c42110511ee634090d88eb716042bf8a5c8bd7169c8c5936e88d313440f1c40d27c506f62c1857f1271008e01180190022007c0f18469120e17ac3c28779144e29ec1cf9617103e1f543cc8945037a4f7452945eb83c61e642f5475387861a0c3ad4697878643e232ac6410e7506f62348945037a289c1d181e30f72103420593652c1a02b49f081630ef21f5453d881f2c2d165e2cb861a8bd725140de8a2703c6179c2f085d9002217ac00f890705420a9c4dd94b104764f841e1868301a209b20f1c1e308d115860ac87cd10420fba200c7e117423b220f1c1e308011056206840b0d0a1a5a0f1c1e3144e29d43dc840d081600c44a283770afa161452b86850ca90dde1a686ed074a20a483688c706ee513a200c1e3144e2664153890683c706f40c08944837b20ac0b08023002204ac2b08401082a20ac4f181bd14060acc3a941bd93c61ee42f085d9003200441b0896f037a078c42387ff1f7607ac7dc47ff8bb217acb1b86fe8fb71e14341933e8ea7100419c882b13c60ea43dc8753108e0b4a3a9c803118220143d0882b13c61ee442387530fb64a548438a750afa4cfa3edc401067220ac4f187b90f0a46a453a47538ac220ac4f183a90cc61a0c53a85890ea515862008339082a26ec41589e3075205840ad87b90bb2008c0088999037e08d43ed83610256280c15983d1105e211c16987ff100a20443d08561049e05aa423c40b081e1b9437687b514e920be6ca82cfac020b3a3edc99913760a5c4b74401880229d4b1b8999082a26ec11a840114ea0ee441589e30752056c3c282492a8a0ffc52b8a7b07920f5c9be873f0fb6280a20ac41514f620bc20a919714f520ce78c8f17059209443a94415882a20cc39f83d91056278c1d4815b004617ac3a083b9108e) (q (ReplayFast.packedGroup 6 0xc6ed821b044a37c46ad9211005a20fc3d681752d45068e04a8e511c5a06dc0018ddb17d2086c1128df11ab601a4908802d107e4ad43d687ab2d46397c0bac1030d7638ea04ace471c5a000c6ed85fb0c8206dc3a287430bee02547228df102ea356c1028443088e386c71d93930d9245ac180902f0fd646c40d14205836e02547228df10bee000c6ed85fb1c5a476431c939d1cbd05d60db80951c8a37c42fb8e2d0c4a000c6ed85fb0896476431c8e5f1e3e38ec0ba9067273105d60018ddb107a223c80c40959c5a02546ad844b0006376c2fb86252e32406209bcc450e12309204ace650bee06dc04a81371c5a37c403685f70006376c10285151c364bdc6bd902d02e908167168443040a386a04ace651c5a000c6ed8399071a0e4c1cb85771b86153c29880951be20cdc43c830b0886111c70d8e3b272609a472c82511851025671681b7043201bc5f480950886011470d45f78006080c6ed41a38962000c6ed80370e8a1d040d186050586490473145158a2e3f9a26ed2630a55081602291e4836f186c7168007040a06440db8e050006376c3a383990e8a0e341cb84dd1ca218dc2f8860b0c1a1824b598e632dee396413482c904a2305a26ece05036e356c26e8205065646d2102c3011c0a000c6ed81b71ab6081401683930e860e5c6f8832f065a38b481787eb2362416c7318e470a2a150c0d1928f0bf6394226ec14d1b8506de70280031bb60e641c983970aee07fc0db806b00de01b46c8828b1be238b46e1832d04ee0c0c26e8e650a9e14c463741b79c8e17dc30d85730aee18fc399889f043a06da399c74507261d0c1cb832f065a18d4b78463f80061d141c68741072e18fa30dc5f71c8e000c1c687450e820e5c30d863f9266554a30dd6f31cca38143988e628bef381472385f70a2b000c6ed82c9058e145473145f79ca2391c71680031bb617ec70281ff0bee145c70d803b088640ca2fbce511c0a1cd473145158a3636ba289c03f23c9137600187450e862ec4ab39548896314646d7443787260e5c380832f23d1105e0f480031bb608040f58d5b2d3637c220ac4fb0aa2148a207c1770a4a149c0258617094a10c2206c50d24e1102e1d880bb2661078e1ca838b05e906f61a983591785043608681bd1ea212347a341bd8922124c861410da2063d7424790d281c30e7c25c4023874650f200cc7072611001e00380e10045001e2588007003224bc0de810d0816001c00c84b1125e078c3cc8a2c83c71b940de810d000e00641a489f5056e12c449783bd06b6105c19c8581024e0bd428981a510e250744c341bd800e006420781e3146606f451685810a2619ac43989f50f3e103437287370e021c1c4b78a20881b001c00c84b1125e06f451685810a2621c489d882913a2102e205840f0b2a21da0dec4b1000e00643cc892e803312c421b81bd003220144a88fe31296103443788c91d360a9c49482a10552246c28a891c881b503c30d85ac837b10dc0de8799100a105454041bd9fc60f3c2cf87630f3210342d6886f11924c248d381bd0e0229ac0a192a2881b006420684dc886f12c446d8595086e244c7f187991219105600c82a105520a9c4e389771346590420a8a0f14c216be39684d70b5d1456b208916893f0d6424f4513803210342d684dd89a2131a24fc583281e127c22f44b18b46001c92444699b8614c4732445f8746137220bc00706b2257a086c00706b20d4c4e840bd87ae229201cc35d237d007e2cf941a80230f648b9400781c2008c05e863f100a06042fb859f0b5221c43ea800700720ed400c8011081a103c00f84170962133c263845f02f2139c08680d10ab223842a785130a2a1c0439994d308d118fe01c80e100461d6c20a94008a13167c31f44b18032103427584c688cb42c474d4007a80217dc3358929000e28220deca811d36282205ed6370073038401188510a120ee440282490f0a06f401c88db123625443358929054a581448b403981c2008c25884d110a2142412481bd08ca00e42d388710faa17ac89987fe8073008c402859f0b3a02f401c45d98efa3caa284c0e100462014428942d096213442fb859f0bb2246c4a585810b5621c489d8509264a198c4838938914b0d7480b485188ca5352104d52b03de0824842482f87fa08c22f3d4dd10e117868a181ff040607ac83945d98b06001c9ad88508a131f5489d850910a2252a284c75127560ebc48d44b1803251ca232c019173a13ac2738465021a1d04522898b0962179c2ec868b11ee28e43368508896313ac232810d0006262c36286c11bb6094472c446588ca139c4524465914a23bc2f387410bb21a2c47b88fd08ca17844178467096120be00187412b0608c441745e1914a00642f387410bb21a2c477846507fa1b22232c38d0e8603842f085d90d8a11942ac86512c0a05e4b6248fd8a121b1472c45098816383c71280191c92110c28448f78022007c06948ef803252d2472c79b0ea10b1600182c4914b00645ce4597873223da0e5c44708a63b3a070c01911ca51ca032cf5501b900c68b493248033006401181830062006401184f30b2e01940704031914a00c40e58a5c91cb16ec070403191ca229400c802301c2179c2ec8011003e16cc06888e10d16455c01880bb270100c620580311ae612346b448e5914a006401180e10022) (ReplayFast.packedGroup 6 0xc1c683971bf6068c0fb822900de07e410282f525ee36940018dd1073215e41c685730e821d0c2bb8d7104ce46b41278c1f18422ccc0a585891c7a36ec2de8d99183a393c2cf85a910e244ec3988890840b068c00181f7045201bc98b41f98346000c0fb822900de37446fd82c7262e36920fbc0970347000c6e88dfb03fe0e341cb823103ee0bdc72682c9178a23ac0018dd101262e7c128824f034507de0018dd11aa200b41188dfb03fe388c0fc805d040a07dc7068607029e3c9c6d28d710432393c8de8306843321a4b834205800637446fd81ff07320e4c6f384371c9e476431c830b1c9507e647585171c7907de0018745071a1d041cb85210c2e0bd437f41a39ae24b1c72440018002068c01a41e7808205da0dbc003040607dc6e241a387fa16fc39541759536207a06fc4b3203101566d88d928053080c0f58de6800300042bc93b500aa4a74000c0550126025401a800301be05d400080dd1ba2374c6a18dcb0206083c02e887f004e1722000c0030e86068c6de8203188a2e9411580291112221c8d891eb10d60004016885d1a9500a610180291c3e189480c4029840600a480c87051c8a38aa0d1ce311c92354471181030c02080422481f882eb1ad45ce40df8006037c96386b502ea03746e88d431b96358c6ea820f207105d61278d711ada34f46b581031101037e00180bf01be040c0ba8dd31c922204712417581be040c04c804b000609446e88dcb041e01742e440df8006350c1288d52817f0b1471940998006026405f8dd2813309441278d728127000c1cc838d04ce4b1c2cb4055812a01540db803480ab015401a800301260374704860704061ad471a8db102e9024e02a80350346079c35a844d0006037c6ea8203013200fc04980911bd601ac7858d8a81bf000c10280df1b9d0816310844d0406409a04cc0031baa02646ba41e7806a01540d1844d03ce081435a8d54840b000c6a182030409079e01a8055034611342fc8003041e086435a8dd520a2079a10cc03502062204107844d0bf21ad40ba8e26840b17e40bac17503cd068e0018dc90bf6068c1278d69040a377c10c8d4908a600b408342199bbe000c6e485fb007e36c4b6c92991b0108160018dc90346093c6b48219040a352210cc003043237220d1c0031b92068c6a482198206220470341a387320e3400181a304ce37242fd82030d6a38441028ddf1e3e381a102c03f0125068e0018dc90406068c6a4820507320e4c5d286b5043238446ef828d04f230220d1c0031b92114c016886b0d6a46c470888890c42406202ac095006a000c1cc8579071a15cc3a0874304d212d402a8e091b923834707818b0c02094410182ad1886311461e8989174a19942488d69034608ac6a48e45005a385443586230e064e3a0d1c21903450ab6706820581be5b920d1d2651bbe5b646c04055812a01542b98579096a000c1cc838d04d208140d186230c4e36c4156848d187a09446ec8e451b890ab671c8e451bc5081601a8095036f037c71e41a38ae615e425a800307320e341348db10bfe000c0ce80dd091a30f40d182a515fd068e97f8644833b17fc01d82511f5d01560018e331ba639243038203089a0674311862700aa39146f4419da41205d69108888817f094c6b14095806a1ae401a86c5173900d604a8e51017e00d420b81e90006376c2b9857703d637c431b84dc817f00d40f480951ca2000c6ed8e47271a18dc0f58df080d3011419a403580d2391c0db8e2d012a39440ba80bf0006376c1cc838d0e8600d41128d5b089238ec9028d7b04ce03f41278ac2806b025472881b71c5a05d405f860d0e8615dc9c692e50c6e39946f880351b86153c2988bfa817f000c6ed8399071a1d0c70d96f70882089471d86c104d239641288bae80d305d404a8e511c5a06dc2bb80bf00d218d472296f3055a37c419086310a9206742344069817e05d404a8e511c5a06dc2bb8e650c5a068c10285470a9e37c40ce843b006b01a49c692970c66356c72f84491c761b049028e591af603f401a419d9c5a01a40ba80951ca206dc0018ddb044a356cb7b802d0892183428c8e3b083236bc6bd824f033a5a743ef419d8006376c3a287410c0a067473182c30dfd068e7328175012a394471681b70346370c7238515044a356cb7b8149096114560db8e2d012a39440ba80bf1cca068c7238393072e1c245ea83370c6e11a69c6843a834702547288e2d036e20ec6f88709205e1fac8d88e4702ea02547288e2d036e068c21dd2552ded068e001843b1bb502fe0ba80951ca238b40db80031bb614bc05f8df1055a399438881a31c8e40bc11287eb2dee46c421dc5170a32398c3028dae855b1d143a186350e45068e04a8e511c5a05d42978e470ab213b471d8b9d088218cc9c68e1a817f14bc41d80bf08d105d604a8e51036e1d0c0ba852f034637c410d80bf1f022fba0d1c0071c5a025472881750e8e1d143a181a31cbe18cc15685f1148e14bc3a287430e463e02156c0031bb618343048e1b055a3962185c28d13ed068e3dd8e2c82eb02547288e2d036e068c0ba8e5f0c520c2c41f92b5040a40c46f842058aee0812185d211087637c4033883b1b8505d600381a3012a394471681b70006376c3a387450aee18cc0ba89630be217cc3068e1b244220dc9088df1040b20ec722854e82eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb160a581491d890aee1ec83b3058a01cc13182fb047651fc30880f1052b0a4414a828a81d744dc0d98049057501ce10c915107b2453411d83b322b2099c0d88073087603acae3459782de2c0a039c3b30476099c1ec821920761854a3f9167040a48ac0398010858b08ec10c83b307b20b14a63839a858b0f6411d82c5226e0ecc10c82dc858b0f6410c823b0766011c88e93a7058908661d9839700060bd41ec83990432099c69b83ff0242165a10cc3b3072e000c17a82f70e8e0e642bc87450ae60f641ff85e102da038c06a82910516024c10c86170d7a12d22f0c3b3072e000c17a812907660e5c00182f502420f641d983ff0732198433a86b50132178233ac29126e20b2a330c3b3072e000cb4145e180061d1c3a28093040a1ae411485e112a5165e00183990b2e099c35a82c48caf004c00480d08c7f55ec94a463b8b0e02dc89c46378df652a49f644dd89ba1dca313c71b0e2a00d2312c3cf06b2188e8d3913108bd186e1e2859b024a4d5a300c6632ac117fe1d1878708bd17e608a96908bef149c9cd85228be30f3c2e4c39f2c4d170e27485c083df0ce422f41cd8faa44ec94a91530e9d016e376834d1b9900b601681ef00b64ecc0e6426184b609841cd45b98c6a1b7c01a4007813e011c00345158df656ec9f644dd8c72463c32b8054896f1f4c45d84dc8967162489c84b30111108e21180c9096d1376a0f93ab096702b433193f080af1a34a094007800e015a15dc007057512c6003968a8957001c9bf448d800e1982234c0072d3110ee00394ee886f001ca624419800e59ca20bc00725050e4e0038bf8866b001ca644315800e5092185c00728f90c1e00394a28597001c3fe42c9800e4722162c007221d0ab6003940a852b001c9cb4219800e0c52103c00726150816003869c83f7001c9b641f1800e1be20d1c0070ce9067600386f2817f001c8cf4095800e4862049c0072419019e00391d680ab001c3c94035800e17c2012c007004900060008055006a02540f88641000608a404b8dbd23ee024c72040518b02167c75e85a906de5aaa01ac055012a190400080030452000404a805503e2014401a819d0e86000404a805503e22fbc3a08bed07260e5c2c080670e020cbc3358bd080cf1d0c000809500aa07c45f7859f0e822fb42c085a910de232403383990726534c3b282951769019e3a18001012a01540f886410006019c1168bef0e822fb4028803507320e3405f8267174a02641d78663026e06762de8bea826f16042cf88e4817f02fc000809500aa07c4320800300ce08b43a18bef0e822fb402880350b7a05b40718beb164a49742c081078b3e47c2071c04720bd02fe04a864100aa00040018067045a07c401a83990e8a0e341c98741072e0bd45e281a30dfe18441348ba5017e1af414680e3154902fe00080950c8201540018067045a07c41cb838d05ea2f140d18051006a1d043a286ff0c220e641348ba50a2e15e42b984b5017e16f428f8bea80cf000404a805503e201443208003073215e43a2838d0ae61d041cb806b04524aac17a8bc50346145c37f861104d22e9404c87b7096a499202ac06702f20254320800100060154118813700ce534431d957e80cf02543208001000601541188137006a15e41c98397020e01cc26786bd099101560378055026e00d4000805100060e642bc838d0ae61d043a183970aee019c97b82670b7a2e74268931705ea46b40ce86c327be026461e8c43188a310459c85850f69067662f8c1705362b62033c06f25ee000c1cc838d006a1d0c09b86b504d21a3402a80510ae61d049ef8099181230f46218c450b0a0f548f785bd1881015601a809500a215e40ce806f00aa16e435e86c325ee025c2ac8099012207a42978027008a133c0bc81fb10d61f7c3f191eb112e019c7038e251c4e4c7c6b540678c4a110c21e80671b6907ee00185790ae615dc6e4844324a5067600080950c82000cac182311b7a47dc4758093812600d402885b90002000c1c687410e860e5c28b86c305ee14640d18bcb179a2e7c5e480990b3e12ac2af8bc6826f00d4000809500a21904001838d072e04dcac18231033a36f447585b90d86145c049872b05ee07ec28c81a283f72e7c04c8181095603520cec007006a000404a80510c82000c09b82312b0606443a38745071a1d043a1839717da2fbc2de8beb0b02167c33585a917a221c40ee913b0be220a4b418bc4826f00d404a8051033a015403792f7000e0e641c6800304ce01bc0c887470af21d142b987430aee4c5c04b809103aa074402285f10e4a12dc2958611013204dc6d48c3c833b0e643a283930e8615dc2dc86bd0522025c2ac81d503a21c940bc854e80ab01bc320929d00a9041e791833103bd01a6085883480a3014404a80010e8a1d0c2bb88af1af9014604a806900a2353c2258e2080a30254000800300d21d0401a838d072e35f402881070a420bd4921405180a237e2083c0031a9e373c6f28e0b0bf600b4313819d020e38fc3618e2e83e3000c0fd81f11b8d07ee001820703f63712034c09500020e4c1cb8069065a596c6be40698006190411485730aee170c034852483ff490c29241f1840e07c46ee41f9800e410cabe41a38006068c6e38dd70596365a0d1cdab05920b346cd4095812a068a0fbc1ff03d637720d1c001006a) (q (ReplayFast.packedGroup 6 0x17b42c5841509624f9a176d4030bd2178c2ed85ed05da162c27d93e70a4a12c627a84b0907b0d341a189c8906b0eec3ad426f906609ba22bc08308ad1f2e52c94fb121110ee1af843a8bf31b9440f85f905f51d6e0ca818f0c470bdc22c82f489e313c44cf42d9879e0e8c2c482d886af0f3c1d18195031e16243fe945b0bfd0b663fe82d90bfd09be25583570bda178c391819104de0ce43ad833284df09bc1e787cb0c46299a3e5c26f079e0e8c0ca818f0b121f2c3fe85ff0dca1bb408a89d905fa0eec4c882a712011f2e1e7862284df17b42f1872314fa0d642c48193031e13c44cf87cb0faa44eca0f93ab105202b4331826f13d11f2e1d18191032a1f2c40f83ef07920cbc19b812d2bae055c48789e901020d7c4ba44f1854e243a1abc4ab074606540c7835714fa282c41a83cb00461ff440f86e50dda1f544f49295022a0bf41dd899f2856243a1abc3a3032a063c1e7835708be207440f88c90faa44ec8d38a6701121ff494a941f22be198c3728115015a276417e93f10776293405d899086af0ce41a1835709e2256a41ac343141512ae4a383a506b220d44a683cf095624ec41bd4f7234d12ae255855109f620dc0a18548906f12ac41a85510bc617b43928270906b12ac419c77f27f512ae4a385e30bb617b40ca89410b023f8c4a68743106624eca96887107d244ec414891f0956246415388d69067251c4a08fe3129a20cc3f189249067251c4a08833123e3f8c4a687430e5a207c89d87870776246499293cf126920ce7f1894d0b0220a446387a30fc61cb4492426f877609ba19dc33b104f0e94a28874e900b1dfca0147ffa31254b23fed14907dd17863858736886f178421b47e387c206440ca814327711eee2c085a88f6b298c4ec8a670b021bb4a8e47b38f06219a34ed2950ae7045489f4437819e00a447840cf89e215cc34e8437019e1ecc19c82e5022a1e1c0c182a70f691ede05a81628f6b260448c899f07960e8c38483ef0bfe20742ad93348f6700a4a6140cf8d3a06540c780cf077e1bec17e40cf886e033c153899a819f10dc2b980cf054e2602067c437074a50f440f913b0d3a06540c780cf077a0bf4372951d0b02060c0b740cf886e0f2c278833900520624153800f003a033c48c80890c76198c9f8898c8f5b1e0c9f447ab80024f3a3c3c74307d2459a21bc4f10d3a15cc01489f1086e288c4c1800f032600743c38183019e24ac05a87ab0f591e1e01489f1086e288c4c1800f003a060c067892b016a1eb43a187868f5b27c42f1800f002e17b43928a2f0e123d8c2dd85571eae024473d47878bc6064c00b80210bda06541f4839b05ce44fc39481470ee616f43c34437801e064c00b8195031e00742d18189077a1eb417e86fb145216043358a2f0e860fa421b47ad8b46530a3d5c74307d24bc23c3c9f10bc617b439496a914391a762b984f100520d9a2b9c5730052260c3c383df0d391e1e01489830a861a7614d89aa8bc3064c8d089788ae725e41ef85438322064c3d944f1a0861eacb1144b58a861562249c59b104d0ede1f791fb0e7100a61ed802883ef09ec13c8f8c836f1bb44e940d78aae170a04cc4f128c500a61db8029000206043a08579001e0074067809928865a1a014c0290bb617b41db87410dfe1a747318789031e00a42ed85ed076e1d0437f869d1bae06446f681eb12a6266c3a1899f000225ec4ca85810b3e193c414962311760d844648f03130100a601483b7071a1d040ca818f01ae0d8c1ff82f705ea1afc3728115024e1eb404c899b14ee246206bc029076e15e41c685730e8206440ca818f003a06dc1ff82f705ea1afc3628521024e1e1c06b84b503ee02646b1898d1ba6124c6e441b780520edc1ae85e1036d1a563848a048bc30edc2f08743133e0a9448745e18bda1d0c2f187250322063c2f08df103d6376a2f0c1910326063c35c86bf051a17846ea8dc51bb209e438489a68bc306440f58def1bd21c241288980836f0d740db4029876e0e343a080290d2a1e1c1ae85e08f0f25c40ca818f05ee0bd43728115024e29dc48a469586c6588a2f0c74312ea0e342f185ed032a063c392895b0e1206dc72782f705ea146c6be41b792b617b43a185e30e4a25d438483fd1cc900a60c8818f036e00a46e843b78f0e0edc0c9819507ee0e6a1dbd1670bc20ecc4cd85db0bda1bfc34e83b312f60edc48c818f07f629dc85b906f022a1a522f0d16707f60edc2f087ad031e094c4b447ad801e007406745e1a2ce17841db83b311ae242447386618b1251149d545e1a2ce0edc1d9839d001e00840c7801d019e1eb409586610f6a178448a895912e2254ca0f858902361f7446383f710651ed63d68191031e0fdc11346618042003c0958191031e0a9433080811d1607ac74647ad801e005c04787ab07ee588a3d5c00f002e55ca3ccd5732c451e4e1ed87878772459a2e2c3b5001e064c0c7801d0b8a3aea3adc191002e00840ca95ab028d1cce92e95cc8e631c4403846f987525892379c08302b11a764bd86ed133519864bd811b1231185638f87e88bc3254c05a8914887707448df42bb9ade2fd474180fd1e1d086605c80b7168503ae58c870915d9035e02380d7096a148479882f680e708641ec823b0766459c8a68073057603aa162c2c51d3e3fc40a78faa858b0b14749814d1f7d) (ReplayFast.packedGroup 6 0x3a436d3cf25e921762c090591d351b761eb923b269207441ca87012c660a32313c68522fd165e2bf85088a171a0c02990d884ef139492741c98b2e32e2030c4e5249500de13b80610391003e00780368323003c0c84007801e001a246c00f0c4d11a6007848c886f003c2344419801e1b7220bc00f08310f1e00784168727003c1c94335801e142a18ac00f06690c2e0078314860f003c18542cb801e0c1a164c00f05950ab600782c884df003c1564207801e081a102c00f040907ee00781fa83e3003c0f841a3801e068a0cec00f033902fe00780be80cf003c0334055801e015201ac00f0069009600780248403198ca73419384023afa014c1f51d65003e43b8029001e0a8c15288f0805300a44368436831f048c9fd4029805221b41e34029831e00a41da819304d2198c137897110ba02b49188181122921de014886d848e003a1e3c3c711b921760c9818f261e00a2104c2092a56407c0fe906a90a350bca0f483d8e0258ac3b44839810e55522a5c4fb0aa2152a41ac3e5019d1f8e9ee936318951f2e69993dd17351ed621795da8f331c1c7ec91a68f2708bc02182288f0f0af49a041e58bf607923bec4fd236d1dce2b788cb02f215223adc5810dda1a7645688288d2b16ec8754661878a3ab2317c77f0b8100360068009028d06de5e68b2f17fe2fec0db936e8c173f040a48ec68bf31684a6f45e98f0e541a04cc5910131098600182608847166421145158b261452205c587081500662cf8018860b11341824323871e0c8a2f2c33d23bd16e62c593e681af162c06b4195832a16e2138c55104e100e61eb8038882b162c20a4069808e01a22ecc60b2489171619f8fe8838b06340e242ada8420ab218bc3df062d142e1f0850a838f51ac0e3448d862a12322a1c3491ecd13761a494b88957000ca5d43dd8c125292171c00305c50b96077966684cf0f0cb2941918c4e1dca01bc3b907ba00da02bc5530a9100de3be84dd0bb100863bc94fc803b160455685810b062cb40c08be30b0217942c18b2d05420a9c5de8bad0476510200bc86d0b51003e2f4800f03021712007c5430bd2064c0c7800f1d7609ac89b83c3078202b402b801d1452005c495401d80ae02b400e82a1079a12ac4848589069a44e200ec4ab137a005e2c495e3283d003e2a185e9003a00841e4818f0cc6064400780170d061a1401b89bd1366238c1d285850ea20aa446389570f460fbc19c8799044d00de0c8800f002e063c150829d121223e446e83a50b0a1d4401b88c70f460fbc19c8091044d033e3a096568043198c3418685004226cc15088f88043064c0ca80cf07360f040104265816e48c2067c74300020b9401b89bd11c60e942c282a90ea2255c463864f0f46404cb11403785420a7448488dd074a161432787512c46231c19c944e803b198c2a185e90322003c00b801d1356099c0568265019e28a4918862f1256285c478829f12ba17e4048843f0c9e19848b392c1006e1a3413c8df10d862e7201bc191006e37c435a8dea806f26ac478829f031e1a546ed8e511b5e17ec01b8e2d205a479a34ac8f10d6a1b0c71a84d70d291986478817d0f0e0f244d58585032228bc33086958306288a330c4d70d2609e413d81f70d863e2a067c0cf11e1099e33185e90326063c13383c307820eec514892b0cc22732317c0ad019a48c449545f98322063c115864f0d821afc508808309aa3bd2010c0210311150e1f285428bdb0f9c1cd45e9805210dc1e388de8bc718bc8f9420383d6080c84245db878620e2067c0cf07861a0c75d427f8e1209fa278c05302dd12c61d493dc819f033c01483c7ad420aa4152898286af1c1c7b5432f816a4f02172c3cf079a270a16cc6b7051d09be3a0879280af015c4e641efa39621ca0dbc7d510e2501a02bc02113be279425585830746015c0f7883d13920f2c0119139103a207c41288c92276211474d952d13d21ed43a185ad2a664f3c0db41ef895600844ef89e507d6063c7f189e90fc627643c39407078e497443840578b060e8cad388c5118e21143d1952d287a27644e48191032a1f8c1f0814313d207bc196402184de154413784ab00ae0b940108851032206540c7835905b21d6c1ab8387065e1c7c2784357831e0b641ab89811416021440289f886af0e8c1e595cb0bf21ff2173c3e12069008613785db001e00842f684b105ca015c41a84aa85cb015c13784ab032a063c42e83590bd20b9417b82f50a4204541d183ef103e1f543e58163015a46aa172c26f0bd20eec4cd838d06b209bc42e84ab26224f3c52c405784de176c00780210bda12c4255826f0672015c380819306ae0b943a183e90f0e4bc4173435786720d5c380869505db050c93b42e58326063c53e890f0b120a9c4cf83bb24ee21dc04485e32271015e13785db001e00842f684b1095609bc02b869d05da13ec2a5887705ca1e1a43bc3cb079e050c505486b8efe3ed234ec33907460fbc3fe881f0dca1f5434e405785da09bc255805710bb0f3c1e58a7d0fc628122b9c6e50ae5015e19c84fb0a960e8c1f7881d1192242431d8a59100a29f40bc80570ecd178e33194bc86af0d5c172c2e505cf0b9c89f42ed8bc617b4176872506424504137485184de17a62ed800f004217b4258c6ff025644fa176c26f07d61c7c402877f06ce0bb42f485e30bb6))) (q (ReplayFast.packedGroup 6 0x461c43985ad09a216a42c0857f120e218c3e8885f1086100c48987430042296c48588bf14861a8c23f91b725da108c48ac4ff059500861ac8157020623ec1e28020922714cc2ce8405081214d48c388730b5216b443187d106b2055c08193fd1221241e2ce8405081214d48c38873120e24b443187d10b5a0d640ab810311b1241e20284090b3a14d48c388730b5222662bf8581126e09244a4453381c6250c44c8a7901c6060422a8a25120a27849fd8907103a207c42c913b0a66156c3bc882914e5243e08a8125023e055409683068a670fa420484050a661c04a8c490781c60aa44b682a7132e241c3bc8a72920f038c3968a01120e242615089b8920f1a94b20489981c612dc2e1453d8b420f4c38881350a7a0cf4159918491030604515484b815a201644c84968fc31c0444245c3830228922a0c9e108ab038c0b78904865f070c18940ff8a820dec41b40e381c60614479832f146203fc509845509aa56bc50c445581c603fc0c28a1311e6020c1978a310e86100c22a8a1909ca46dc48384ff0a0a22048d5803f1da115ce1a98736865f0cbc0718185030624b2197c15b01c6102420287e10ae6168438381850b8628642c485331456216c3ea80e30f0653f48e2886711e60e744c2832f139d15ce2b980e3030a287a3f0c15b0b0e06142e1c57301c6287c2a0c73f0812101420385a10e0e15022d9c403080e02dc2c384968ae715442b980e30b66286407180ff1426242426a88f288ab038c07f8a130806101c0c1892d0b0e02dc22a884b092d16ce07f87aa8ae71e2427685b88837100c203841a89c344ec3ea92950ae62242071c0e309c211fc2de85b301fe100c20280010af6141486044e181c616f42708551149e12dc9fd8a5e81c7038c2c593e881c713840718183126e0d643bf878314be296c1e788370b86293a071c5b701fe00049e787e1100a16fc07191b7085a13fc16582768fc3060c49e84b70fc2253a402c0ff00020d6447b93cf121e12cc5348805096e29fa487c3cd079e1f844e24909920e16fc20290f2920f101487048f781e209da443c0010af5170e2c488f689c313842e187e18efe1a8c27692f30b81138627684e10b16170c443462f8b0e1be2270c0ff0306241c3f0862f09c229223f0c909148518be1e780ff0b0a0e943f0893106b2135422a862f07dd241e488890b11b216141ac88f7120d1386270894e9213242c27089488b87243c48485c31212243c07f8a4909c22442487c5bd27f5138626a84e088ab100c202808308a924363088673091a3ed2484c5510306241e1e784b706b224f431d89029203020c2b0484b9082212a40dc6630dca1982317c81b1049170e0c1894e81ff13a4317855701fe170c0c1894891fb109c9b548f98b1e221e3c185c08b630f3c1ac863a896f0f3c41b40ff8aae18bc25b80ff12161d042c785b112220f3c41b890309f623e207fc5570c5e162c2e080ff0f061dfc53f40ff896e0f3c31785570b160d6441b863b01fe29a4527841f0b82038e93880e325b103fe25b8359079e18ec31785570b160e8c20188fd14b6107ca6b90c3022a221c07f856091fb13ec2c5874111f315ec478c403080a121c8a090bd084e07ea430c3710a8520de20484050b421c1c43091a68c5f155c25b862f106e162c2e082a705421dfc43cc9c52a7e2682179c41f10f21b94a4f95db0cc60bcc8ed44298a925424a9785010a061ae4b34830b08520b2a41bc8f1096e0f3c1d28359106d23c625b83cf11e2060c1ac893d0c7602242c4852d149e198c05694ca91e312dc1e783a511f2156c2c4835907de20744648f0326121c0493b818311e123e625b83cf074a23e41ac83ef103a207c464913b0e9e1b944148415084e44fc25b83cf0306248409082cb280a249c38495690ecd23e61ac88f7879e0e942ff85730ff918be25b83a50c5e24441e78557030623642c4858b0c4a0d6448185ff0ffa13ec8a944b7830a12da24ec84d093912de47984e9096e18be2ab858b0c5d12de0c284b691e3050c49344b7946223c451588f7143e16840c1892d0e7a1024203815b096d23de274855511ee45040bc84c92ade121c2368475008a07ea47bc7730b81038e3aa86890a52038c92748f18f06035a270c403080e53ec2c384e08b87163c2e1445f86b2117a2e1c7830b8514f620484050e2214f2473c7f7141915b633194cc896f16242b688150fba12dca328a18869f02041a7815891cb06a4326823091bf096417146af87c201640c088df0d5e239447388f491df0b240bf48eb82de2be2473c0c711c11abe357941091c705bc58b46af87c205e402c88e307260adc09383bd00920bf437e86f511ca3ccc357803491cb01644718393018e237c0c088f491c7238c18e817911be01640c083e10182028414588f491c7237c02c82b7077a478c69b80c10725237e02c8127056e0ef41af95b905ea000ca1c80a111be0e4cb6b48e1adae0c1a33ed3ed0df619f246fc2b706be56e4966802491bb08ec1c482bd04d24594024802488a3114486b844521ed1146228844b2181236e2ca80bf0a55235ea7c8d2e915f0d6c0de47ef856e1fba456c597231612c2452c6830ef24362284c5850a11227e843956300e1225e2ae855b0e0e14ca447c39f0236221eaac816291030b2c8d748798b2229dc4488115118a3c8493a48778b26) (q (ReplayFast.packedGroup 6 0x154c2a391410e0204b40a18a0107a6227a25bc47f288501563a18775070e01542bd8659231d100e071840314e621dc9248020892b421c4f0440381c6100c376854088070084a6d80e3004216248438540870305e426640c983f605fa061c0c3019200921b9c48705a716540a081fb017e23f207fc6ed104d008601087e1096e03fc169818106e50dee2ca84fb0b990dce39f858106e6167c2048407113a0dec75e87011fc6160447985a910ea210c27d8403080a22fc3ff8a1286e716042cf837313b606043e88a1e86e71d8c2cf8373149e16042d4887b0f4601640c080ad100a1cb450f43738b021d242018405120616a443a8843117e28ec071841f03021e2c47642d380420dcc53480ff096e1f8448182d3149e100c20282490d02287c9f683cf13b6553c1cf88230972210c26888bf286e28ea169c59f0e7e0e042998115024e0b4c4ed438189ae240a1b9c7e1030212dc07f859f0fc20dcc515838114b615fc4834381879e0e0408a812713ce553c1a5881d1042209446487cd108a42040aa85ad0e0204b4485927709b2154c52143818b3216ba1b9c4b701fe1f8429a837323820f3c08a838109f614544ea834b2a9e207441088c90f9a42040aa8701025a153a1c0c57f106d0dce29a8115096e03fc2cf873f0fc2470450c83730a2a273c169c35305a50dce26b88f285a715fc2018409080e16944378871102a200442483730702125440d82d28a6b1f8425b80ff0a6a470428a883d0afe27541cf962d0972207446490811d361c044fd88fb0286136493b8553146d20f625b80ff106f167c4834535892602b43a0859f0a6a4f3c50c45358a6a23ca07fc4b70fc200840718a6501fe0d4c2a045c38e42019a2d7d4d70f5511569e7847f09ce1d1400080990346154c20f935881ff038c2e180ff022a038c2d7859b08aa2784482839f0e820f3c07184fb0af6240441b839f079e038c48088f1147d16be1e783eb01fe04543b180e314e60e941f7881d103e2084464913b0f9a049c4f08155025a16bc41e92768b5f038c53984030a3614643c586ed21bd03fe07185c3079e0fac3b180e30b5e29cc3c583a507de207c89d80ff1c8e154c00040ff81c62414071816f13c203fc41445af879e13ec071877708aa1b944f0954f10421e7c39b87010e1225bc50044b78fc2008407184b70b5e29cc53285c714f11ffe2a985468eef124c2cd95bb0cc1145609385150925171e3bc90d9121a4ca22d7c5af00421f8425b8403080a171c53f818114560d6448583e92a6e4fec0919519140e279c38083cb073e5854159881d104620944038843108a0c4445f85ad025a290c26885530851171e3f081810fc2171c2118a308b9b154c29345c78b8e244415382a110f1171e21187e08b5f00843f084b714da108c53444b7896e16bc0c08a1e8b5f240c53680e314ca0fa42e3884f13b512de3bb84b70302244451885c713d61ffc3578a5f0b5e283225bc7770b0217341f4818111e6546442784b68b9b1ddc2e687430b02100c2028855105223044208181117e165427d8a130af6154c478485583020fa442789ce8e270fa438f953a8b9b1ddc2e383590e8616042e6881f1042209489d879f108a59942d6866309a2135c38985cf0d46048c38086c71097190439c4713a79e27522e7c6a328ad17361d2943d07de0f24a8c871f109e272a2e3c5810b9e17342e386ed00b60d3441488270e26230446288550f3e2114446873b0b5a0aa426c86448eef038c53c874301fe038caaf890507d2038c512816f13c2016c38087770d4a242207fd3cf01fd20de2a98a3e8fff4c3428187ff1221140e281813b023a4aca3ffc0e314f21ffc41288450b5a1344165924e8fff0a8439689c5141a0b24a0247e1804224f407189430fc215fc2c08937238225223f0c8d901c6250c3f0859f0e7e100c2048405080e22742d4837b10ea47bc421868d117e24c4275924b1c3a135c49b47e1929e557c30dc0e3031114ce2bf8403080e212c24944b7911623a207fc0e30b02161452a40218a6600840968135096e249c30d892d01fe25242c0859d081210142d487b910de248442c87e1017903fe2c980ff001e253a07fc89901fd186e25b80e3132512de2998021030204d40968881096e27cc35789cf0c3628ac3dcc5810ffe20a230dca190e82186c3dc891314611ee641b83d529e226b225bc12d026a220448b8581026a038c3dc84b714b656bc3c544b7896e4d843bc8a5e92274f54442c915236d1ee644284b701b21ee452f48859226102420289e714b612dc53f8fb50e02221443187a32a9e0f34a7a89be922f167448349138d5e219c50349078b5221ec3d18409080e241c44e837b06e650ea483c37d06ea50ea476c4030812101c70c8e17113922062ce857f100a02b402c88ed0fa2272c1f088e90afe1f4405680590b2a02e4440897c91db02b42ca89f311e60f8405c89851103220c1e08177023e0c1a402c57f0a6a23cc47686af11d21f461cf834b0812101c00b837b06fa227229ac403080e15fc26b8804804314cc48384050812167429a918710e616a42c0802111021014204859d0a6a461c43985a90b021f441e2859d080a102429a918710e616a42bf88591152233c0c08a1914623ecc4f986af139e5444372885f8e0e15ca3e8c88108471de406c40218a661014204859d0a6a) (ReplayFast.packedGroup 6 0x167c5a794d30b521c0443987cd02a511f62cf84f908fa4d7c623447d8b3e4d7c1d8847d187d13e659e8b8917020ebc23ec47f0ada04da057c59f0b0216ac43887d5227602bc24a9465283e4dbc9d580ad0f2a32fa057c5810b3e16ac438913b0faa16bc0578b4f252a224433581150dca1fdc63740af848e16042cf85ab10e61f34438913b0faa21bc464873d07aa1a4c3b4868f0e02054c0ad9465283e4a5444893ab015e045c2fe86d50ce2224c23e84f91029054e1d9866b16d60d7415b80bd0ff604b4029807902a6055c08a835b05ea069459445af8b3e16bc5a7935d181916be2c0859f0b5621c489d87d50b5e4d74a32941f275657bc62345af85362cf229ed55f020e14f42d78181172516be2d98d390b3e160c2d785eb199116ce26b94f11a5516be2c1859f0cd64d7c678833518a114f669c859f03022e4c29e941b199114f60838c9703022e4c2c183d50b3e0f6c1d9866b29a647bc2d48cf10e021a3443a835d017a1f0c0bc83ff26aa014c6958079016e135c296c27b0209142e1538ba2896730341508c34892b20a45ae4407856e44a21bad0ab1d9a3dcc8534355840e2372191d31b0ed1043e2cd87da820f041c41981072c062c44083810f15ee0dd4589410786462c4c58a81070b3e2c443c18107162a167c58883231626060c549810f15ee0f3c2ad86f910ce2b72191cb15080e2a4c083810f15ee0c8c55e83a5079e156c2f8835515ba1ff404485ff22721b943318115015a50d481d8aa9053a2b3a1aac339021e2bdc1918abd0be20d541a08add15522bac20dc3bb034a0adc3114407820e2c542cf81831621043e0c281071622167caaf8b14820f041c588810f030a2bdc2038b150b1e1dec133853d1579101e0838b110836043c0838b11238a2af43c1818515ee0e8c1e7858f08be0d6441093112a2a1e7c584868d09e61a043ac86c70dca1952087c1071622106c58981071622043c57b8323157a101c58a83b10b121dfc9a3886b159e1c041e686f915ba0d6404491390cc602b406b950f16022aa432183b6880f00841918abd2a7e2b3c1e783b10b12056c39e88ff080e2c2422f83590a5a207c3fe80890bfe545437586e70cca122c08b8691102e1ebc4094407820e2c441bec3cf06b212ca191c08506fa2c22087c407020f041c0878423162a12540c08af7079e54fc1918acf01c60d641cf940f0e1a19ac56e88730e022bac28587cd07c20adc03c8157053a04b4554835f0661125655e8107021e060457b829905462b3c55494f108131a9ca0880f129224d340a381c70216124a191c57f26c22c22087c323162a2c4c0878af706eb0fa42c0884f2a32222c56e42018b0204dc10091ee86472c4c24a810f8302041e08383750ef2102458a4075821e116c1918075028d1026083837515261e1457b85af0b2606d42d584d10746102455e83c30d0614d458496cd09a62b74580834d2a2a1d8434686f10dee11a432386ca8b5f21ec3d1845e8a6b1a0c3a087c708fe139c28e969488130df458480bb0a590df6a788f76820f041c2048abd16260dd4549878115ee0fa41d8953f109e2b3c56e83cd2c4d041e58a83750b460df4584878b162606d454985a910de21c446487d522763a6cae893ab15d6041c56e437d962a2a4c58983750b4614d4464837d0f15102658984091526021458483750f022bdca7a8f7688132c545898a93010a2c2429a94f111922b3c2d9837d88123a6c1be45418db6081414843758cba186c1ba84959fc62bda1bac5af06ea54fc56743758b462a4c1ba8663036a0f5424a84d10d9a1a348f7449587aa168c2d78a93092a0dd433183b52b2a06d42d5869310e21a343ea925d0d9a4dbc2758add0ab2567224ac49515ee0f3c2d78a930a6a23243b5868d278512560da854115ba1fec24a45af957a16bc32ecb131526219ca0d8adc8b5f16bc30dd3fb162917361d982b706ba5b1a2d7ca93010a2c2429a94f111922b3c2d785b385322bda2d7c4091e060df64388aeb0faa44ec94a88910dca0df22a0ca93036a506229ed3471eed12ee2cd86890f8e11fc06694170a4212ea29ac7d31176138ea0f95ef275512761d28f03226250f224ac66b15d5106e0c18a9288131624a0741078cc64fb45898587056e0d741d987fb2a8a1e2458a9129020e2c42203c18516210df608a811b0fee2b721bac3b11622557c09b8b1481c70d6400b40218042038c0b0861a81c7038c01085830812101c1ba85350e7a056c44e849d2abe1254488837d14be4f3c00085530707138c179437d8042038c2c184d708350dd643b849d0e82038c0108375279e244452f84d70b5a22542d94375893a0084071858302b61024203849514da16a444e941b10de21c41be8375070627ac40387d502ce1bec2a1811511cd14d624e955f14fd14ce1c3877526e6064225cc4fb0b261d043ac918f0dee0e1c0c8865d0ee91276071859f0042160c20484070e7e056c44e449581c616742cf8a6c880b0ee420b4403817612743ec433586ba01ca071c0e3120a125401080e302de278408d83a90b1229cc3a0858714aa15f42018a79080a11fc8dc8a650a7a280444b885b066a1f543db8996892b038c2038409080629e439f802102b612e440a87d30042038c0b784948973038c2018a790042168453284fb02de2784843811b0fae1f341a986f3147e)))) (q (q (ReplayFast.packedGroup 6 0x220c2ca84fb0e8215ec243848503f61ccc03391410a9e154c28d87010c721c841b387b701de13040488797079e420446888d3108a1e8c2d684d92a9e32da3dbc59f02fe13341e484d1239a1da23c7c8830f1e04ec347478f8f1e05fc1e487af89f6153c3808ebc8f1f220c2ca84fb078203a407782cb017e05dc0898397057a15ec3c784c12282154c97b83670f2d1e6e06381fa8f2f0b143cac4d92cf11e4602084928f1f153c380870c8efb1a0c06381a704d51dd61cf96428dab030436a47598d064592399c6830cc11a3e1658141092b07ec04a84948d131c249138e9a885313ac21441938326407a340c0992c6e042a30dc3632b2914d6085878501310bee0f1917705f50a360d2915904d61d54a5b42138426188c102828c89770fc41b19258896705247e1443b81022ea2192cf5101e63e6a0e9c1810217042c04c84ed238a041c97084b28217074c6868107064a042a0e9c43b03a6041ca7884b28877026429a81d38c3612ec34081070876165c0e9443b879e21bc43d88c90f46420438084b3054e0aa42778ba92a9e0f7c21d8c1a8c37062404c86810976041ca9f868909ae186a344c5ad2a7e0f0c3a0886f10f623243d18e9b2c5a0a843478c6f023a318a340c1890d0212ec04c810708461a22340c099020e0624452953f0d0112ee083873326ce12ec61a875926be2dda3acc09926c2041c25d8c35054a2f7c04c8409020e12cc25dc73326ce026425d8b7728365b3465744bb813212ec04c86830cc20f0c3998d110e8234142bf866b19ae1d642ed823b22ca0f7c8a880490c324104311876b840a59023acc1070e663444682859710e61f3404c857f0cd6335c2cd83e10eb232bc1a98883121e0e640bc926105951d6604c83c30e82041c08e868e8e67062421180988dab031c01246c78b0615fc5c446798d0e19e401a411d86be069415b943903c64b34aab823d023a0092285cd110e12335a259c50b09651ab61a187328d1f1a3c5ef82a117711a3e154829f18f51a0668882a1193117f62778c528a1351948c585088b67085490e402180420c3a2d8c7d51d0d13be3848c2886fb5a945ca4201840202e405b8b3c8403311c05a8b888133041c01c809904020df447b8c9686fb0a840c28d0e8403026408382011a1e34ac01c82a1192e4d1c0c18d390b622e4a156c4ef0aae527a04cc0390bfa16cc1568099020e53d41538c5303060df459e45fd813216cc01c82ad020e1a042fe4689854e314a340c0f1054e0aa4af88ba88bfb4d1c0838681030617f41538c4718520d0431d4681879e0f2c67946238e8a470a2fac7450ef916cea9f82ad8132041c31185f50b6600e20e2c2ad1f69008601081c48ccf0084333467580421e5a338c02125ad174601085d08cbb00843c7465580421e422fac0390bea0262311c2a1054e30322fec2a7167917d62fa8107106617f430dc2a1191917f6a7d87d5103e0a8422f8c988beb17d415081068beb060c5a74099813208060c280388133026410080388b5f1f040824201820e2ddc2d782008bd70f9434283bb0476508481d947f1172032c102911d0ce916be279858d08fe16cc61a93eb0cc609f496c94cd009616ba2d9c47f09e61634342827d25b2533406585af88560004442877d0616504a100cb771a0a021461a953f020e2ddc6828c7b010a30d405b92310cc651943ee88c711221b9410083bb020e0a7c5ef9435034a556a2bbc1011e290f8e1f184f98efe5402069c21501a648cc90d42ff8b7e16ec86a4099830600e6083803901320bfc6868325aa7e0a9c62742ff813200e4686810b820e0a8464a409988fa0bfc085809883a70a9c623410b820e0a9c08584f8828f08ec1f287430fd21a94356839b22e61b7c19287288217041c078941129e254fc35382a9204246845d481d303a20e2c0a381c7021656040bb44f9820e15dc08382a11fc632621ccc3e102fe13e41c98579073251c22bbc3e92a32213c38082a118c60d643ad4099820e11f42c08039013253c4a9f8d05186a135c992866d0172230c462884d108a17d424d456d87a201c204cc03908fa15b41f49519109e1c0404c8cae8adb00e463d847d05fe041c2858d110b0230d4a418d050a1221c489d856d105232ba2b6cd1107aa30d4a418d050a12160426b869310ea1f0c346829f04f62f7c2b69481020915b603c808309e2508c67e42b984760f041f2942128fe53b410282910cea047488e82b90aee3a9229ed3d7290e0d7ca92447d820e00e423e44f9872651b424ac48728e111f668782a705423144a9f8c9685ff00e40c44201abae32ba01cc0391a6a06040838b910b1205bcaea8cc6807300e4af280390a7a0604083858129e254fc10082ff0faa21c42d685a909ae167c69642ffa85651946234201972a2e2459e859f09ae157a0a9c59f26bd00e6aaf8038815f107c2ac912281330d4c3ad40398a7a041c0c08581007232645ca80990b5a134426b84d91a5a348c2c8841f24e20bfc96c4099abae332c1d888710faa44eca15941f0ea2314c05686632a1e0a7c5fd40398b3e02bc26884d709b211f401c809902a6575c65f41538d0a21443ea88710f7502662c0879b092900e62c0815300723234642847f0d0a026201cc3b10b020f5427c8d190cd6534c1008ce70e02191c32780bd29a200e227cc3d50b0247bc346924a82a7) (q (ReplayFast.packedGroup 6 0x5fca028901025a16b443987cd11fe3cea00ec5a309e200543c2878100d20aec056811309b20074ab783fd1d6a0836a0281de803b000428f801d176a2fb45f7840d26aa0f543c3859f0d1a3e1a089c01507fa2174483820d2ade044a483d56f057600543c2878107ea01a40c087ab120213243cd804b120d217642e8f8e91ff0d241a98bc090bb03dc76241139dd603dc7ce406980d2044c0bc88ff10ba216a3e2c5ad0f8a041242dc06b0122069c01f826b0cfe216a47fc06902f2044c035890310ba02440d3803f04d61afcaa492a2914323940bc885a822701a40bc811310bb154c214411380024f3c034817912062394089885ba5461c643908468822701a400a81811206168c48b921d0f0a5a043c0820b02f20fd40f483b507d6091c07784f125464f94117890d0c821b1435f8649022604542d6887110ea1f54421885b08af020c22b8eef24023ae242dc85b252a2d9c5ac885d170d1a4e2808724861313ec9c388a080d3005447f8015120601a4349855300da479497b81a704d61ad418449199a6612c466846938d26023442a469387ea1a4c450c4b701211a4e27d81a7007e09ac35f86928dc346cc2908760896f01b48a04069802a01a437084b680d3501448180690aa6193c4504069802a0fd4481891700d21af4465c4cf090e0322034c01511fe0054481891711ca10c42d182bb11ca000427888cb00d21e1427d83f5076a14acb26956f0736096441749178012069c41796b5044d24565a988291689244e1ca823f06621c6401a46e181961b82488c7870faa216a3c3d13b0faa507c89546e1818a23f209ec13d0f0d044e135826d034a06a41ca80950dc2044a486c6b9045d227611596d12345087e10f889d04d522060d4822a8417135c26c87c10cd6337a0f9d17f110209a20f6c1ed041607ca485c8171f3d11b62368475008a550a259c4b31fe92426a8b865e920f05fc0a080910192028c15d49058f362402450c22f09f622848a0490387fa0052480cb2517ce2fbc2848bec91ff0fd40bf48fd87ea032247dc1a5296e4562479c65725ed1a4e0bf8141114208bc11481a7012107861ea869283bf4cf495881df03c249ea349c1f70d2523c64788e8901fa3c52478c0f701e639f20f9c1f31d7123be2c0857f19211b8628086e111db53a401a48e987560ea45bd48e78566046cb2c48d982f654ba46bcb7d1a2e5ab4a0f48d18ade50ca462c29d15a922fe1dd81a506be543caa38896916b0f2c1e68ac6914f18d4b04489d807e488a44cc05309d64b7c42a4897877650a244ac1211169224e2d184d70f823f8c46b488d8cd62c82445c42d019612f241ac23b10692206024921c90f3342c65a84b116f921ae213846c90b734745c284b119752156275842903f62146074901a8d1f01148d94015802a59122f6c743047617b2206c40d282d07b676281f520e1015e3628eb4802b015c3a184fb0b2a15ec24384852a6e1a8c9e788a511060f041f4919d0d1e515c06481fb11c2549400a811f0e2a1c6c24684c106ce05dc9ed92f711ca0b1428f885111b6554cb3581ec90a31fc430681ec909b193c368876f0d9521061ac93d08b33052c855440d8b32033423f840c8d1f1a3c183481586b20d361a4834c828b051409e80248f1f069489b434d86a63282070c3e90cee19fc24681910d6a515a03bc349179d015e02b807715fa038444187330a2a2b8c1a686e509f6166c3a0857b090e07eca08854f15aa1c041e6873723f6553a03bc0e10a2a220c27d8815079e166c3a0878f00ae15ec24381fb0f5e153c2bf870100ee553c56d481580ae1e3c070851515ae1ccc37284fb15ea15fc2cf83530b5219ac4398ae50f3e050cad687368f7754f40aa4133aa9e2b82070c7bb01c2015c3c794052cfe205457e8b1b161e2c1c57884d302651eee07080570f1e59fca0285530b461e2c40a8afd16362bc43dd83592986209c372837a902b19ac5728fe315dd038602b878f2cfe13ec40a884101c21254ad640e1909a1c3457d80e115ad213657e8b1b00b62b8a420c8830b2a0f040bb811f0595205640a8058907b05e48a04815818e205241bc2b7066d208e38694d31591206e3908719242901de898908080af015ca188076902f03ec0798f58902b140c165480585520a7c64047e19fa6400c0a590a685bb000c16e47d18d8609b23cdd351060a229c85d4797879e0f54a5340ab828207ec04a80aa892b03043cd40778b46015c28183c111061abca61851500b203040fd80250f6e45042a988e105960e3c1e492a30e02125475e87c10b5a21cc3cf879700ee025c0d282fd23360bd23cbd0230c7a06942b9d60905f912562c0857f1a120a8464840578f1e015c24a941109f6165444191410aa600043e091b90b5a121c438887310f644ec3cf87a30ae61f1c3cb940501de0b2c05f928c8f2f51643cb47c7996a4d0c68b47978f2e0fbcaa783a519a115ce2ca80012372121439986e500ce4a8c38087210f8e15cc65a47c78f2e1cda24ac1791106050409d84948f83136426b8d1e8f770d9c3cb90aa8f6f0f94477479786820d2c654405780ae1e3e06684b68c7342547668445213d11462288922896f4f3c25b800081c31bb402840578b3e168c27d878f0b0215fc31c8cc31a120e7c1a583cf07de207446487690e12038467588d70286015a31cc78f0afe) (ReplayFast.packedGroup 6 0x2b4a12cc04103c653aa047c4b7011d087e9799386811f4e1c047420da32616c2104d405298208320fac3d5158d07be3a392bc80cb0ed430d402d8daa05b49a0401fa5ee09aa00ec20f03ea4212003d53f003a1f143d58006803b001c9e587aa800f087c0f78179003a00541da80071e56007c01687fb00ca01ac97e8f29260e09ac27582590d9d019610f81ef002a00740038179003e00b41ed83b509d61b3c3668647040e51fc12e963e805b0ed41ed83ff2c3a13ac36786cd270618243238319005a081a00fc0152c6e007400a8181043e025c0f781790e6a0ed41ed83ff0672001c7959681003e1fec261820b0b5a21c443992a30faa1e7c3808065248e0f4c1ea8bb118d6190c39c4065847e212c104401f802a060400e821f03de05e41da83db07fe0ce40038f2b2c3a007c95180650e021c8410385ad0d9221cc3208544843f07bc0bc801d002a0ed41ed83ff067206040038f2b2c0a186c130821f044a198c34186cf09a25a0495187010b5a21c43ea913b0512491c1b783d307aa1d44639428985124eac48c428997361d6c5b14261803a001ca118015003a06041da861b2c0a07bc0bc83db07fe0ce40038f2b003e0fc426092a30e024f943e8968104c2491c1e983d5168e228c62d42618b5a21cc3cf92a30e0200048dc91410a221ce43209629045611440cb8261197a59245c342598c8e11ac10382892cc108feb408b2f18020964a0f41ef802a0f6c0bf940503de0ed400e961d025a0ffc19c8181000e3cac19b84d109d6219c2d688730f9a055c79d8081120107be00a801d03020ed41ed817f025a0ffc19b84d1047e01e419c81ef0b5908fe00e801503020cdc27583b50c360f6c00388cb11e202b426883db02fe04b41da83ff034e1404360864904d208fc2029681067216b4438887312221f3479d450191e2012c056866f2d02172a18cc7190e420c62278c6930a99130e0d882d705d24d0416543f1ac7649bc131433791da0d52144c7252c1251da12ccbd3016e223459741738c9a00d2003c17304b2001c3e28096805b0afc19b4007800e1f140b94007803a00541da959502e6130c12c81cf003a1a7c003830100ca081c01640658e3205e4951402d848e58a432885f30c1e00b438e829f0a3d00b606e8ef520fe43ac318802c800f05cc12c8289003a001c3418173098609640e78289098a1a7c00e8007040e1d14280857b0afa082c3598369002a0fc40bc84ab0b2a450428880651209001e1b4869f2c52194493185d70f0e183c80e916b000e4a8a144c01d2b32005212cc1730f8a096210fc3b50302087a12cc17304b201ac00a83b5003a58140f484c3048e02441ed8181007e069c02283ff04d60894acc86832d02082c06e90cf221a59b48754259802a0ed400e959502e6130c12c864f09e109660b98015076a0074b0284c50986096411095990d66193418588b904d61404937857b02f215f410582639fa6400c0a48ef484b305cc00a83b5003a581414484c3045606a4368830b07e205e413086df2545067645c83b528ba0ffa0b9c01d04b205cc31986b30d76205a0b9c25902e65484131417384c6096400e8015076a05ccaca88ff280a077c1b495990d361a7c27586b7120e09a49118395008e012c17e819d08a20824480490787e2237a47fc01d11e1098e00e817304c623b647f857684c700741aa4259803a00541da959504b21aec112835484b300541da801d2c0a05cc47686572c7202b430d959504c6134427584bf0d6e4bdc45c889d035209643f8830b0a0215ec2be88b9076a581425d87530b9711442e542638cae1b4447f8263113923fe80d961e91db005447f86b711d923fe1da826d04d60e440d380aa91db00742bb4817902e0d5404b92fd08d601b4a9748178f0e0aec328884308d654ba36dc3d70c4505ce0b98817003a1b6c47683548db723c4a90857682e7007400a81730d761acc1aa82250446402a1aac6db2c7905ce47f869f003a05cc001826303521b4423484bf0a023db20b9c8ff002a0ed400e96050d3e568c1aa820704ba05ca36dc10301f63a220b9c74502e605b41f8839b0db656ea1aac8b906aa1b4247fc01d0aee205e27584bf0002597a2bbc8170aee242a476c097207a517a1aac4bf2cbd076e0ed8355073507ce11d83b503e5172e48885ca86ab0afc0ee835488b7076c22d401daa7e00723e8c7410fa10c6618c88ec8fa3164c8dc40698e8615ea00ec06909d60072055c17f0276032424380aa8f0f1824aee43f59f1e03cc79e40698fa21e1c00a83f500d2133435a817f108740f47db92888f0f1e1c3e8c01d0f8b05e4a2f4787803a55bc278c55308e9115e6009129165d007600a8785003a115c00a8069012e168c3c384f109ce1b1436183f507fa134406d83b5030205e4951956b00ae240404187c5015a1f4413583951ef20cb447f840088af00543c28457002a01a404b87870b4613c40008181279e007e26c84d70f822dfc00f8cb688af0054034801d012e1e1c12383fd07d606040bc845703da1cd6ab592a288af00042d6887510861cd432086b927064f3c22b89008e6b00047ff93cf1202020c1628eeb1d8a146c39a8ef08f0f1e0400a440d8bae45c2106d4052a620322089d34311462cb200ec069012e01a400a85a307fa0fd43c0878509e2007426884e70226083402b41138302))) (q (ReplayFast.packedGroup 6 0xa02337c67f29390bbe1d488e685bb0bbc16e44d987a61362336c39f11d1192e1e187588c1f1d2404c45f7800e1a022f9c06b25f9178611d828284ff0f4413f457187461ff2207c571081d136609a873086e70d242f0403383d600ca122c3c32aed014e0df845105020dcc3a084d106b213642cd83c5002a1454b2f81ef090e091425b805306ce4ca420b90ab0a361a7c266849302fa006c92c44d9ac0617cc26c9677093e2a422f9cb7f093e347a1b9c7412c8a517c1b9965e815302a41224281837e135c228828103ea15fc00385d9227a5a9c2cf80e28503580c0df84d708a20a042ecc3cd079e2b52140c0070e8215fc0df84d708a213442ec859f23de19ac071868d073a0e841cf84cd225a2ad41408ab28bb3001cb0181bf09ae5a9a2ebc12d28bd172e2c085ca8ba70e941d18b8c8b970e9407145c3879a0f3c64945b18b060e8c00b4451837e11443ca8af5037e11443ca84d315e511462d89593037e07d400384510b9619ac2e18cd48b97135c57d8ab7075f0ebc3368136843f1a7c10f43818d3e0e022d8c5b118f2001c57a829b1865170e0a1945e8b6306fc268960309ae15fc5648afd07aa19ac8f7882315ca1a34380853f82863aba288d37d1875140620b821f80ce1ad433041db99b64c9461141bf837e087c00385010a3e0e940ed833720560f3c130433795622b3419b8ad483b754dc2808007043e076c45a85108a3f2b4c1538c108a03087c1e68501074a0982280c21f000e06fc15082991581087e0df9593043e31e463f80071592301c0f084c38abe4c9433685670f51097661d8b7d010a342a10fc1bf2b26001c0fa825d0286087c228c09b15f909760ed8ae503ee2bf20fad53703e906fe12e8451037e168c0038501079e144426181da8a232ac41d082608a0340ac56a425d837e168c12e84c3000e076c280857f1df514062cf85ab10de0a644648e9b156909760038451037e0a6412e41bf88a206fc63c8c810afe167c2d588710faa0054603937d16922b240ed84b7828612dca0241bf88a2168c0df84c3828650140c484b781d203bc2cd84fb017e07bc2a785c30eed06fe0ed8ae515ea2bf41e881be88db02ec55b43f18b0616b4437887111921f541f88d0b08cb19ac66a43f1a6fa0fc474d8c3a88a3591406c953700a50fc69ec8b64866f167c2af431987760832130c3590ebd09761508ac284132df45b281f78b3e11920edc053000e076c0fb82090afe0a6c634866b27f6026a104c1db00a633549fd8d0b212216b20fbcc23186615fc33593fb1875076e00381db03eb014c9fd41e1980e02e463c41dba8b20a9c1508c13181630140dfc7090afe491a091d37d1561026e8e98c8080cb0a9c61040538136001c2d1806501d203bc09180530f1649940c481b5878e124a032c09b00ca168c2758123264d026e04d87c500c9026e03285a3036a4f540c4878b09d6026a0dac0650b461cac003813b09d6133426486b50d361a8c24381db0f1501360df804d0092124a032c5a300ca048c3c58515031105c601f879080cb01942d181710d7e06d43bc81890cc21f442ba88a70a9d06d60b886b90d8a06d407780e900ca168c3c583e92a3217640c4950925e644b429f848d017e18342954171836a03bc032800702e24f9495141b58b4601949ea878b0312205404d84d10d86198437292a30e0222ca04dc4cd25461ad4912866080cb05e40a085a300ca048c029878b0122026c01f84930311019609d85a30e56001c032878b036a1af436181e1099d06d62d180650f16050409d872b000e06d40b886b90d7e132c0f0c487090a076e1228189078a19848939286836b468c34f84cc80cb0d9c0a080070d46549426686c500c905c61b3806591ea08a47f2822e803f08ec0ed4007aa7e005400f83db03ee0194003855328be13ac0bc84cd08da132434f86b30c96121c4218171084e0322003c007002a0ed400f83db07fe07dcb1b95990ff601941048339030206d400093cf2d7216b443881e102f2130c12c81f50f5d096658d925d153107862d688730f9a05fc096825903ea07849238709158d096658396d3155d07de00f8015030213ecacc81f70aa6517c2758547028605e43b984cd0bee1a7cb0441f7802a007cacc8007030206d4b1b81f7028609842cf85a910e244ec02b821f87aa1eba0fbc015003e56640038181036a0ed41ed83ff2c6e0da413080010b3e07d42d493cf23de21c443996b9109244ec3e680572d6e07dc0bc87ae83ef1a3419c84fb02fe07dc09681410436468c0aa9581099e1b242ef85d3022a11e433186ff0da614aa106d13b0419007e00f801500a6087c2a981ec843f0f6c04b81a506c609644708141012107b627d80531132215427586b9043d015e56993431589007e00a8181003e0ff402b94050286001cb1b878104c206d439a83330e02534c12e8ad30dda2b1202bc14328be50140a1885b1141007e00a83db003e015c2a9945f09d605e4ab7846c80af00541ed801f04120da400396370f020604130859f036a000404b85a910e244ec02b93cf2d71015e18c805703d90c660898a9e803f240c00380152c6e1e040c0826103ea06d48f78ebd0e0213ec3ff868d002a4a8c0bc8141099e133424386c311fa245c0d3801e8513109c237426196362b8caeb8a9883eb0f4c0fa4209a67a082212ed4d300a2) (q (ReplayFast.packedGroup 6 0x82a0fbca91210e2b6a007c0152bca06040fb800704123134587800f171e179c2d641f7802a0b040fb83b906d107de2cf80150582060400395e504125a040a983af0ff607da1d7c5ad10e244ec3ea968103da4d7429f8b8c83db07b459d42c1800e0054af28209075e313458782c10b0216b443887d526a610821d7c1810f0a5a042cf8007002a57941048153075e07de1f6935d03ee2da21f6c1f7184d0ebe2cf96810b5621bc464887102860fec1fe86dd075e4d741528b26875f44ec6258b3b2686101c60c4153875e054a10cc59326f212e2104c20903cf00540d7c7e90e361c543528615232e57942d19411031e03c40c48367099e5604ab78485090e4684810803503f60e2c43481af046200fc0f342098432082430082a704121b7c00383ed185e0d0430080150b5a21cc3e6941126ee04b479d8c4487db1b7c2bf82090c020a9c2cb88730f9a21bc40383cf000e005436a837107da50449bb9021025a070479d830d1849180610480070afe1b7c3008ac315e20e841e582608c0318041d086d48413082410cc4d70afe0054a8b93772d71082610486df000e00542bf81810da6086466e8afd069216b443987cd0f7633741a485ad10e61f3443a87c301720f943158f3b26ee340a10cc57f000e1b7c104801504320604369859f0b5621c443988490f3e1b84152857f03021b8405c859b0e82001c27d85150af620541b384790936198c33086e50dee1bc4026820503ee1cec39b8bcf13de19043828703292208c4333817125f51b860fb8ae48433001c37082190302345c57e80b9066d086600382188dc308640c08c3a843315fc2cf85ab10e244ec0c081f703b5082610c80070dbe00542bf820907721e141b4d5950b2607bc1b4902084331b7c10c4451950a421c5594219800e11442cf81bf0b5a21c43ea913b04320e049928b9a88a315fc2d588710faa08642af937d16de07dc5cd421988a2399c10c445188a215fc300c1f715690fc63ea857f07e2130c5a143f18c020fc456095d715091b7ea8b80148dbb0d8436e43f18c022aca104c3f104111b562cf83cf01c51b4e61d81f718451a8635090b28d273a1457d440587be483a1b4c785226610140ee81d506d1173654580b91669154e001801e8a2314445be44c3a10e4df4610442183022e3a1c0d41f26fa316205ec345065d0296052912d28c102a62c987d103de02a2029c30b0701005602980bd002a1084aaf8c928843167c0298007017a302c566801526be06045a640bd802a014c05e85530986001caaf8420801f160c2be9681001e2e3a2a9c01500a602f40c085830ac6156c2be80072d022cec1dc87852266463c27d823516b619cc1d39229080a2da4390896e8987160c0c08a90817b00540c0801500a602f20f6d087183102f6003955f017a054c0f68421853631320f6d55f017a054c14d859f000e2cec335941b0841054e5868b0f1522167ca0d913315b502f600380d52abe0ebc05e8c4d171e4d4c05a95d70faa331443885ad0d26154c0f68f64817b167c26181530cd6534c2d48b690e0221c40a1913b017a14fe9a18b5a89872cec33595d70843534c6138c190e02050c05e43af961e2a442cf96b72bae16a42e68ada86f70d8c11742c18f0a1e04699405386f60b0426b8053002a0ebc569808503022a1a1d7c37b0582135c0298015075e557c58d808503022a621d7c37b0582135c26880530afe0ebc1ea91ef29a619ac34687010a7e2bba1bdc2c109ae13442bf8015000e2ac4aaf8ac307aa001c8f794d30cd61a34380853f15690cde2bf84c285830dec0038053002a0cdcaaf842105810cde029800706f61d8c19b859f002a1b4c9ae855f03022d4a369c1810a132cc42848c10866f0cdc56944d38b5a21c43ea84d28d8b2ad42af8aee86f70054aaf8053030216b443887d5000e0dec362829b1ccd1b162d688710afe534c38086c505361142362c143017a0a6c300c601168222b460f4601a2761f54a329343166511462bf84510a1219ac616445183ee2cd21bdc5ad10e21f54003857f0432167ca69870103ee0dec0a180bd08a2134e9be855f152d114654288a315650dee55a8aef010a2a2a183cb1b264a2b0a160cc9f264a304a140c35316c107d62d6887116aa07d445183b318cd07d689d8c9f16aa4c949a18c13041a319a09ec143027a0c1a029c01506f6014c2bf81f509a6135c00386931572167c2d488710faa4df40c08a8e83eb00540c081f5002a1e1402983b9000e0b041408218858300543c283b90b261d74378918f0ce644cc0fa80070e8215fca69870125460f6c09d814323720b04243923e83eb07d40c0801483eb16b44388849002a1e141dc857f000e07d42c987d10c02463a1c0c6470d9d0dee27580150f0a164ca2f81ef07021012091c123150d0a06aca829b053e2d0c5d788a306c6308210cca990e1e2b0a0fac1f5016e02e459841f5a7462a1a0dfc219153202ec561405390ee0056228828103ea014c0df80150d26224c7f18b0c802b0054140845100a61aec0fa85c32c8a0d641f7837b0b0223bc14c8c4a86f72094422881f2276503c699951d10521b941bd8cc48d770e841d28c4a86f7049c1bd469b971a3f8c5c7421f8d36087a35bc04f0dc11a4e3e09676823b0f0408e468987a61a22340c34b111d19f61df867c881f15d420742818912) (ReplayFast.packedGroup 6 0x22248c691b10ce21954b8b91e708f602c424b41e58b2e21bc464823f0b2e21cc3cf87cd10e221243fa886f1192135c2bf87072aca21948d3835303c2301c4d4837906de1cdc39c82a50dca1bbc37486210cc2198c12b849b059a11ec379865d03c908062cb886f11923ecc438913b09ae4d9c2d1878b03b608041058281051730542af8cb285031ee4af68be284c3048c0d480070022042c9b3857f0b5221bc4648fb315ca1abc56b857f0b5221bc464887122761a4c1e2859b10e61e7c383886506a6208c34687370dca19843ae86c32935096655b937d151903b600f86230cfe081c102954a803f08ec1f083c122ca22e4060801f07360a2c07688dc841b220c2ca8258841755941058c5c8353048c0038011021615fc0d482b903eb1abc38387971d7906a60038011021607d42cb88730f3e048c10687330dca06a4383834d0e6d06a63728683000e0f0408583e104c208ec2ed8623213a06a43b542618b2e21cc3cf886f11921c1cab2873706a6317212cc39902f203bc07482cb017e4982106c01103ea165c43788c92a7e001c085820d047f559462e420d800e042c105d56504131ee463f420183d20d6c040836d06e907d6091857f000e004408593670e0e16a4411887110e60ae489d879f15ae20a41a98afb0e6e079e372873282475914008c0110302048a0dbc1350415048e003812303ce03540df84d7036e0ecc0fa8b95168616742af82a517362cbc3c2861a83eb17548998380836f135c2d181f5172a2d8c5a187b9054a2e6c0db83b90f0a58145b887270e163daa0fac57f0baa130a0f3d6370afe048c2fb84d70b3a169c43987cd10e21f544378807000e079c0fa872704022dc409a870b09ba0d2408a8209041608fa104c3b50c360d8c85286c3112d08069ee946506de0dc42a18cf883eb048c2fb857f09ae16742d388710faa079c89d83b506ba0cd415b81f5053e115c45f81a522ea198c17a86e5022a1d2c0b28b9a83cf079c5cd87b916c5079ea328918824715fc0038a99020e501c43887d526fa2b0c54c940710e21f548438ae310de201cb1b83b515322c6c12c916d041a069456a833906ba2abc1f68af0802306040084113892239d203ac7112609004603a83b9002208042cf857f0b5221bc43888c90faa3ecc08984d70f0a082454581e702465044a59831d204108263ea857f26fa44cc2284113840215fc2cf85a910de23247d9801101aa001c089820904c217343c2872706ad098608980d507721e14b02826101720a947ac8f651ee639f404184eb164909862bf83b90f0a581458e859f0b5221cc3cf870706b6083eafc8736822715fc2cf85a910e2001c089857f0b3e16a443788c91f662a2c54288730f3e21c43ea83b90b461e14b028a8303ce048ca5987fb06722a240dc819920ca1c1c06e855908ce1ce41078eb282271f542cf88b726fa44cc55940758022167c2bf85a910e244ec03a84d702262a149928a9682271f54194937d158101d6100857f0b3e16a443788c91f66004403a820904c2080400880d5058a167c2bf85a910de23247d9807507b6044c1d9835d05022d041528865165a1a3478986dc85030adc5f0857f0b3e16a443788c90e0e2194028868d0dca4b44a85812105924da4012411384e6167c2bf85a910de23247d9807510e61e7c3e68871227621641f8855f01720a945b0828102261c1c36e836103a21cdc39c812d1e6e1bbc79d92030bf10b162cf857f0b5221bc4648fb300ea55942cf85090abe2d4a104c57f0b3e101c2d440758afe16a443887d50d8a134c2288a8505b62b02008d6370022080426b859f0afe16a44378871119254fc267832909dd0046b1b8201000e0044a9f859f0afe169443788c900ea21bc464857f080e082203acfb32aca2b1a008c3b5000e10ec11d86db00ea19fc103820503ba004203ac33504760ed41ed917f117207cc13486572c720e6c91585e1062e012497e80752b2a04ac35e82c4880f21c43ea886f1192101a21dc59f040215fc2d28871227621bc464853f08761fecab289148877167c2d2887110de232421d88730f9a44ec1da83fd0e0e559448a8b53056e014437292d122ea04548a58b1e8a7f167c2bf85a510e221bc464843b0faa101e20393dc887744ec1da843b06ba133c10684efaaca2a1a267d56515a510eeab280568403001c08385f701aa0804083859710e21f542fb84d70a6a10ec2cf87271ed60df49ae84ee8877041c26b85351eb217dc04c83b92c0a10eca908e7c887710ec040937d1651101e1b791a687db04d4385832e84c32dbc2af8b34841319ac5a3956516d5079e38394d2802b0f3c1e58cec800f0fb40f38423000d003e57482a7184d001e104800f0dbe0d640038015282203c4353812d099e09841b883a10d12309a130c3cf04c2134426641e783ce0824003800f002a4ddc35d8407099f2c3c210c2a71899101e1e78fe304c253e458641af87420e7c60c400f801e08241f680152a2e33540d784231a163a6c1e98709119e14544058cad2a7a01c20d7c00f04120054a8b959308ca06bc68543fba6861abc65643ed801e59121d7d08719590da61d083a316750b061e585ca841702041a28156801f0604007415381e215da007c00f09a200540a994110d4e468481086cf071620eca594153801e0054af282090f0a5a040a9951726ee))))) (q (q (q (ReplayFast.packedGroup 6 0x542c09082dd0482009208ed52d10e61e7c3e6887122761f5443788071192047469992951122045437287f719da04d4385834902ae0c4c39c8079038207f4320837b17a5047689d87d51f66469cab2836f02ce05a408a80ad023a33ac64883350fc62c3208ec1371122198c37287f718da40ec613942b15d1036608e952d10e21f540d4819501b106a61d78b74832b54b443788c9234e0dbcab2870710e61e7c43887d50b3a1e141dc81f7032a2d6c1a9820e832b421c0b4935f18c202b43258c18823b54b4437887111921f5489d8133210e33146619565076204746564133971a1ee45ad411da10e05a46618c61015a4eac331917f03da50ac0fb40ed8016001c6968d05000e002c5c4859f0cd6506c2d48ce7197e21c415b835d076644a48998d2a81b32e3c8438cc4818f046cabd40c183aa4082029c3b90b264cfc3ae867b0ce61bc4029806681370f841e0823b01d9015e06380c100230e4c3db400b8022580c06c800b07d600441f495190e0215fc003810b0b3a16a4439879f0f9a21c489d818f24a20d6439c80e30c820f3402b9411204204b4195886902ae51ec1b3800d00f220aa02bc00707d6042c1f48057054e147c3dc809a81b3002c008857f035246741f58007021616742d4887b0f4621bc403818f01b2007c1068c730f72316a06cc59d0b5221ec3d1886f100e0f3406c80e30b960dc4150854315dd03661e6829d0e86172c1508133023a2ab2067c35f25a1026e4278c0280fb09a41688760803f0f2c430943c802f0f34aa7400b8016004400b80070136042cb22842307d2546438084d70b5a21c489d886f100e16740c786a305160d4c9a18c39054a2f8c00f807d01e24d34a4281da803f0a6c61c400b803e026c2bf80170bee135c2ce85a700220fa400381b70352166c06c800b0d561aa43b780cf062a10dc1788678819f21cc3e68871109220542cd8067121e198424986630cf202b427e81e50931002e8ce85a309ae17dc2bf859d0b4e21cc3cf87cd10e221241f4874328ae033c005919d07860fa431b93ed2986238419c836b095604b40ab819500f214f2067c701102a1cdc37286610cc60f0c4878493015a030444d8499019e0c9c208828501de236a0dbc09b036d06d610681888017002c00480c7036906de1069644803f026c00b8011000e15fc2fb84d70b3a169c439879f0f9a21c489d886f100e0fa4b2283c1028e063ca8c8701041a54941b38815003e17dc39c8641036e4d0c0fa8cda836f328409a81b702ae2f0c03c822e83eb04d42b641e1810255e200bc0170022001c04d810703ea108c2bf81070b3a07820fac57f0b3a16a443887d504b10796208852a80b30adc09380592b6e0d7c33e41e18b5221c489d8692802f00440c780168353026cb22419587d25574a2b87e714e251ec0ca82fc802f005c008857f000e026c083859d0b5221bc4038ae515ae06a41e8919d159106a61598542802f005c3579645002e0eec008835d2a89048e1a98ad68137557c0084017841a005a00fc20918b9005e008857f000e041c2ce85a910e21f54aaf8a8d210e2b5a008c00700220fac04d801f09ae042c2d6886f10f6201c3d1801702460d641538c2f07962184ae5418b84821012091c0110136007c00b812305520a9caf68bae8247005c008801f013641d200bc011003e001c04d81232a7e0fac08584d70b5a21bc403857f002e0d041508c74802f51642ce801705420dc42a18c7482470834091401f81360044003801f0afe06a41f5810b15e216741a085a9002e21bc1b880b1900e150a00fc123013600442bf8007003e02c41de81e1020e16742d4887122762b0c1838741287209040c582a3155d078600f8ac305322b52058c0070022026c091801f0afe041c2ce85a910f61e8c0588ad515860a8caf68aae838f07441e28283051e1a84121850081630f3414c954f1841007e35781070afe16742d488712276071c571839f01622c6c341801e816302c43a841c7820e15fc2ce85a910f61e8c57185d92a9d06a61e58af0825f0eec11d88d52a81026e00883eb0afe001c04d84d702161c1cb4440b18cc6007a04dc0110afe001c083807b8e0e1c32008c01100f604bc61d8afd09ae15fc00393670b4e0a945f288710faa14440588409013504be05880070022042c03d8afd2d9a1a0c2bf936709ae169c439879f10e21f5443c86610dca0dcc1068cdc816315fc003801126ce01ec57e84d70b4e21c43ea88d702162bf4058936709ae345c2af8c3b078215fc2d388730f3e21bc40385a30f16049c02c86af057233743938c81026a1c2c1a483d10a860dcc80890b905621b940bd88df05f902c69b384d70afe169c438913b0f8d01ee0d4800700224d9c085857f0246098426b859710de23247d9807b016204bc1f286af0e0e1b4c3b282a50d1a2f3ca4880f128224da40e381b483170adc1af95b9072648ea097c011024601ec003810b0afe07d2058c07b024609840038011021606a42cb886f11923ecc438913b0d5e076a03ec4d703c231fc19b8c0680f7001c008810b04c2165c43788c91f66048c0d4820103ca01ec6508c15054a57b45e1407b878a166c2cb88730f3e1f34438884910de232426b857f0e0e21941a987370e721b9437786e90c4219843ae867b0d86013406e818b059a0d3c379815902aa191403e807b025e) (q (ReplayFast.packedGroup 6 0x2a8497b43478e0e1c2c66e4015826a005219bc7070e162dc2097c353025d0cbe3cb8c8107a23372195c5930a4e1adc29141f78ec607da03ac5a100e904f61f0813c86470ee4a6c40b1849202c218ac00718c900861e88020860f0e4448942fb87860bea02ac0550ee10bc655380dc85b70d447bd41bb8376094c79641bb83764172168c6110dfd0b3e2178524859b1644293852909fe10b43db42c5837e2c3a160ca9915121e9c54640c3818605da15cc75d0d861d82145c4ff11290a163838bd88407080c4b0428181ee3dba137c23b0f1e19dc1374261889243b2100c56f2575007600e896a829b05341004259a83e4ffc560424389e2152211fc3e50a064c3416487cf019108b635184cc841f0ecc10742198faa44ec271409f813e0092109c4e725b1083e1b1954484170ed4b0242098bbe56f20a6c4b3029e05347d642019d463b340a58e96815f15d405741fd8e160d1c19784a70e7107e609a870b0a6d06b60d69682815f1644057852a83ef1c1c28541ed8e162bc20f3c3492911001e0d1800683cb1c2c67c41e3812e20e20d1c4e729e61a7c23f85f50616068c215949883b717f43858c2e839f04e4b6b41cd87d25014a8d87130e3e050c41b835f039d071e3c59492836f1bb439b88a91156216489d880c83530acc1e882ce832b512c774418f809e10c20aad025045904de34386f70cc1003e01a81f92cdd002e08d81550016003a099c5c50ed1002e00587c8809b0f142cd932b009901f6400878d046601f2097c7071fd2559203ec3c300f9047627d8218821f0cfcad940318062469a076c27f1039038e1d881cc81b306948ac88fb08b2078a063c1991e6902c611d83d9076a1d0408787850d06192c3a994b303e60674b1c909d062e12ea03dc2b307a657aa02cd5eb0fa5007e15b82fc8033220c05f92610049005619e800f818e421a005c55d0f49001e003818f001d001e00380190846003a003c00b003e001c00c81d3002a167403d8059194a0b04661405981b200e615980b0803f060400cc0150016001c00c801f0016005400385a300725a04a9688710faa07dcb40952d10e61f3443887d50b3a04cca0d8ca5198604d41a4941f01fa055a028d37510ad006640a80510b3a00646528b5b195a0f2c2d840198b3a0064159805901630f2c3ba80b110390166a0d8b7480a301445c44019a8362da200ac0190d5e016400a4057857a015a00ac0150032002c003810b00f6038c03d809b01da2c341538c4a81db1ee456d82a71831038e0718825108a54b447782a12cfd038e0718cc3002e3242071c59d0f72172c1e68c6080f732b43dc8d0880b3211c00740518b06341465f83590df24dbc08d83cd0fae32343e687ba803f21dc0074019ac8a0056aaf800f8016003c0288015000e34b42ae855b0302342c00c8ced026a1c2c29b88630f46203c00f40198016003c02881811a162c3c1068420801f014402c81810016001c00a81d3003201ec07196cd27fa04d400740e38f4e4ff409a8ca480f715742ad807519a9006602880590016001c00a81d30d5e01ec383835900321e9c4678adb0f3e0a9c39b81e7183101ee3578181001632b43838353041a038c39b86e500f64ca2071c7070aba156c45488c910b255940ca853680f7060461986af00f6198433d86b50d7e013414d811d18f10166003800b002a1604695805101da016468440759f6604d403a40598f4e4ff466181350d5e33aa00ac0070016016469680512a5a21bc43d88070f4603b46858015198a007c6768b0f05520a9c1508bf7189a54a46494015aa9e170c09b801480f7060457a405980a2038c02c807b01c6014409780590016001c36a83a12d9a311a097c0590016001c03d8cbf073e1b5202cc00b000e04bc0e9952d10de23247d9818100b233520cad53d18f104be005800703a654b4437887311921e7c7d9812f03023352097c00b000e074c0c08cad15ea1c1c1a9956510ca1ce439b8c790d1a1904372809b0cc230cc33d804d023b0474152948d17b9047604d804d03020f841e2874106da084c0e381d12922090411580bf24ca124a071c0510016001c071811d1a5a34cca9683a510f61e8ca1e812f19d904de587809b084104be3dc86af19890476071800b000e01ec7f18d2a81c7002c0718d0b01db060402840e380a2002c00381d32a5a21bc43888c922763ecc0c08d0907f6335206cc7b919d50146005800700a203642c186c72d022e3c1e780e32d9a0da41ac94f70031038e3d38b5a81b30144005800701b22e2403d8b8e81b3001c005805101c60e8c06c952d10e221ec3ea87a3225e421ca1e8115093e331467696cd0df631343f7835f05462fda071c69b0ba603642ce952d10e221ec3ea913b0f465b0c843849f1a663314b32943d19da0adc05680e30b86094c0978c4c81b3127c69640518016001c028857d0ab6160c363968116ea2e3c1dc91332c6e1e143ae8b5b16761b9438385e506a60e9c5b487372c0a22a44558b27119220040cc832280a3002c07680d900a21d04a96886f10e223243ea91331a162dd42329565056e31e4aa08c3326a62bd2028c0d92a5a21bc43888c90faa44ec0288d0b16ea3424ab2941f275631e40568663207630cca158af480a354b443788c907b60ecc08e8b8f171a3ecc383956500a22da45a686e5056e0d743fb82f717c2) (ReplayFast.packedGroup 6 0x5ac3eb880305de4cec33896050a0103660c0862b2c06127c1e780950b620d2c06c812d028619c407582b30622202c410954e81b306043159603093e02542d8839f282219ac25b8671067e207400b409581b202540e696032abe171c0b7867109de169422a862302ea1cb206cc095039a4674a9296030b9e0384aaf87010e2a1c6c2e3816f075e11a445a84ef03660e9437e866f08ca0edc32086430c3a1404b3a95bf0dbd02f639f873d096502560b7845501da06041ed83c7035a19c404a890903be14043358345038602f483b80d911be42b40c940d9878e02f407683db0302025448481ad03be19c428083450cd6070c83b80d901d60ecc844819d0cc612ac34d83890406045431a8572833b0f6c0ce826b047a06c40fd88e081b31d4c34182eb04d502f61e380ed03020254484866b035a19c428081df0a160ff43c280eb07a20c6440480bd025a517c0f18464812b142c1d98363034a565406c80ad2c72195c04a8663246213bc3a082fb0eae03948dc4095834a09a49fc8d370129036606c828d09dd06b61d983db06ba0cd4a028143056e405c17380ef29d21c643908f23035a00d21e3c6230b4a03b40c0850b26fa1f74463932505eb44cc27740ed81da05bc0c4862b047e188ca8b867106821a24a08814105ea0f1c24a85a50a2a0e840ba83ee878f05bc31183bd02ee124c2be83d1074a0fbc40f913b0ea24c9433191650b490bd60b69339078d049e22a862281db062409380ed0d5e0622076d1cf075e05bc315866b093e19c417a82b101da13bc1f695130d3903b639683a501d90bd61d7866b0ce2115431182f506d618ac14c85a5034a5b3417e84ef0dca161441345158a2a13ba17ac2f507da069434e46e18c560f341d783ee8dbf2204234469d8d0e18ac335829d0a01171e0c485338c5605bc2d585c70b9e1a8c2ea83af0e021bb4a7985d30b0a1a7218dc35f063501660ad833d0566016484344b9888e3bda130c45304c101de1ac8076803f0eec00f430585fa0adc1b541cb870e540a08ec11d0f360c140e542858e160a1221dd0a51e86123c849411d8f36047422784411db9047676a8449217d01a62c7855109f612e408e80690a6610ea36ec3590dab1c1c369c3cf2d19122e24588128d8b0e4cb0d80248abf171424b85e70bca168a1ecc04b25dd07de0fb83471a21054e0c1805182a61b145a1855f030a2cdc02887a7167901461ec8051166a1b1e0a1914087b315442af405187b2157c0c28b3702a61b145a1812d2c5a1c2402843d98abe15448a0415382a6157c1ec878316810f663638b370abe0d6454281530b7a1b145a183cf16660e941f7881d103e2084464913b0f9a0f6459e845516761614a8e86e5227e045409486f310aa2ce20a9c15315090bb62a882ec82a71b1c0a994f11ebd054e2af84ed0d8e03540a98f5e8d8f06142af46c59066157a361c55127d11af60c085088d6f575c0b783148d6306fc05a8b8e8ccf13cc3684397872e000c17a45838b060a9433346ab853e1602354c6ed025d0ebe1ac8353075e16aa309c60d0c261b4234dc16f07a2117428546938b9a116414e84f087130e24ab841c989c2207a003c007039103ae00380ea8d13001cb074687800e51a233ec007232119e60038cee8ce3001c576466b800e2b42333c007181d192e0038c9a89b7001c26d4645800e34ba31bc007172d18ae0038af88c47001c5854621800e31c230dc00716d918460038ca68c03001c67445fd800e33822fcc00719b117de0038cf48bd3001c67b45e7800e313a2f0c0071a41177e0038b908bb3001c68645d5800e344a2e9c0071a0d17360038cfe8b97001c4ee45c5800e30722e1c007198116c60038ade8b5b001c66345ab800e32c22d4c0071999169e0038cce8b4b001c55f45a3800e30aa2cfc00718a916760038c488b2f001c5e44583800e2eea2c0c007175515fe0038bd68adb001c5fe455f800e2cfa2a9c00716f114fe0038b988a7b001c5c14527800e24fa28fc007171514460038b5e8a17001c54a4509800e2caa281c00717e514060038aaa89e3001c5f544df800e137a277c007162d139e0038c8e89c7001c5a844d7800e3252269c00718f9133e0038d248987001c68a44bb800e34c2259c0071a75127e0038b188933001c64e4497800e315a23dc0071a4d119e0038d1a88cb001c581445b800e32e222cc007190d115e0038c4088a3090c34f9508887719642f444378aae14a2103c67f040d002e1a9800a88431d143a38034821f001c5a88b6d17322e5c0878b5e8813001c9fa4195832a1024880844f21a1102622996ca87db0fb4203c007291510160038c37292a2be21fdc00719fe31041518bea87e3217407d81031cfd0fb60038af9157e0a6456843df800e33fc58182a1190d0cee0038adf06762c5a07fc007062a323c6388c9b0b0a03fa1ecc3cf234d0cee19d8aec84eb09d43a743d1800e238a0b7c00702dd0ebe00388ea867f0cfcb0c41ed8e0e07b20ebc00703ad0e0600391c5114a345215ec85f115222ac4648801262a1da2065c8b907be08ec1da917f0736032c06282bd0592116c012437d81ce1f3a1bdc3612be5081e11d83df0c46081411d83df0c4645cc0ee8553040e09a21bcc3530de50dd635883e728e90dbe0cb964e86d3597c0e94357ab8230ca029c4eb00a50d4619b837c869b))) (q (ReplayFast.packedGroup 6 0x25605492c280ff162c8dc407b8c9205ca02cc01b0aa220f402c4063a00e16647ea4059803613b4266404da68a340a01ed08d212e1114762402d805a134c1ea84c2805b0f3c1e68498803700f427d859500b20f143e884870036018c016812503f6152428d821f05721332016c063003600f40c0809500b212dc3e88487078a1d042ca81ef09f6115406c84930eee02b437280670eaa01ec026802d0a9e05fca578701244a18f41c883c9099a0b94268807904d2065c0a8807f0702134c2fc81e7115222c446487c30a5a1d9a03fc2a1073e553c310881f10024cb203dc059007a1ddc2ca81ef00ce124c031801b0302025425b83670fa2121c1d783e528220324169849502e2012cab780c100fd00b602c803d0eee124c3e88487096e0f143a0859503de0254026945f0059013609d817b092a449c91f402d80b200f43bb83c50fa2103c28b849325ee16540f7806700c6060404a84b706ce13ec1d7854f02fe48bc31a838f080200b402682290d25018e01e8181012a016425b83670fa2121c2ca81ef09f60ebc07780f102f202fc2a4945f0a9e124c3bb851725ee019c31a840107bd006e02c87d1090e00f425b83c50e8216540f78455012a4ca434b84170d3e018c26680ef01e202940be80bf0736124c00d912680c7016404a803d0b2a1a5c026807b21b2060425b83670fa2121c1d786c100c605040fd80bf02e2124c118804b00ff10041fd406380b200f406c85950d2e0604a08840680b300f40c084fb0b2a01ec443848703de01fc26080590f160fa4a8c848d27aa032425a8125059d016601e8181012a13ec2ca80d900f6221c03f84c1280a0d9c25f8487075e14bc9fd909f216a3e4c3148063087a20fc95a809d041258242a3854f2172145c0a080590c724bdc0798f44813b42d485b80f901063b3404b81e9245a41dc037821d11b64e4c364407f807a060427d859501b201ec44384870af207bc04a807f0a9e02743c580ff280a1c6439080ef098a00d405f958d027a10bc8ca40ff8f160ebc1b3840d214e427c92290b701f2020c22384411d9a42bc436909481f3116c37684ce813b01fca08803d0302036422a83af012a14cca9b82a101fd01fe01e818109f6165406c807b110e121c0f78095028605041b380bf03f601fc1f49519091a12d40ff87b480ff0ebc3c590a702f23e4c07c80f51d9a4bdc7a2407ba8be13ac42882d280b311ec38485fc807b036404a8059007a50140a180db00f6517c22a83b12bae001c2e1808327ba02dc26a85ae80f701ec22a851e80f700f40a1807b28be14f203dc05901b200f4a0280db2a2e138c26a829b00a2020c2c280950a22050c0c483db06a61bb441488c111861f343cf87c30de60b6c39b8105022a1af438080ad027a0d840d38389066100f622a807f0a3e00f403d833d00b2036404e84e3282254fc9bb812d00a214f4992914f1e7502760c4955f00fe115402c94ab0e920254139810e80ff00f403d80592ba21f5c40186ed05dd01ee02c803d2bae186a01ec0d9012a184401e85c329e20c5414d85c50d0a22e49e7403d80b2025428883b101b24f743ee88c70fa6201c46487d70fb202dc2e58189010a48c444885c50cd21994aaf953f0b4e0c541e9829f06923c0c373870904fe159c3b3837f056a09ec3488279013a19742e883130fbe04b4098819f28be19d4003807f0826046401e405980f618dc02c91c10a3d01ee02c807b03121154b1b864482a30c5415085aa80f7016406c807b016a054203dc05900f605462cf91c10b3901ee03d80d929e2054414d864a82a309240c4407b875a056c02c80950c8a170c08d81630fa6580c25d873f012a170c06c82a70536174c27395170646180419c807a815302dc05c805080b3025402c85a902ea025406c85c501521844a8b812785360c52054c09501b2171405482a70b5502a61dc878507b60254b0185a707a614442e2937d0fa6201c1d6873f0e82056caca8339024e2044158839b01521c24a424127846608d48d0831480b303644c980ed07524f742c387d70f9a05ac0ce80590bee1754aaf812680b3122406c80d507524f743eb87cd0fb21f0c2c380b70362580c08d80d907520704a0880f103120c8c9bb812d0672054404180f708f617f46ae83d300b1070606c818907b61e141dc959506720704096817902a201e404182bb09d606b20e0c0d902fe036c082808328be06b20d8c0d907524f743eb87cd023606243c283b90206565419c8158835b115c14d8458833b03640b59517031206743c283b92c0a160c14d86aa833b192c14d859e82d7036407683a927ba1f5c3e6811b02d6050c0ba83530de6517c2674175ac6e06220b5c18901b203b41d493dd0fae1f342c3955f2c6e17dc093c4b307a60cf408d86f30e12133c2eb889e81db264c2a986372c6e1e141dc80d900a203b4b0282a50d7903b606c805101720e9caaf853f0e7e1e141dc83db0c360acc19e83d30536138caca941101e24ddc3539021052204b429e81c1107608cc26a830d0d92202433188490f1a15ac2b1849a81b3049c06c84ef0b0a036407684ef012a16c441488c70f461bb431583ab0dc20ceca8b866a81db036427781810a160254070d5d70b61036606c878501c1036606c818881c302542d880d90a16046c1d483b90492188c2c396370b2616943ae80bb0dca) (q (ReplayFast.packedGroup 6 0x454a138bd1012e0dac0f080810c1616f4766407387d62b9c66f807d00e622f42fe863b019101f603e8ae68193060c5b340bb8bfa02ec8e28c24818f0fac45e40bb854e2b9a057c1830bf901f62fe82a1268e31aa03ac2112cf501ce1e583cf19c901c6aaf866b09321adc271818109a61e9c00d84d6805308ec1ba402182de000a00ec00302de00742f4861b0c2200841ea8621003619e40eb85a100e1008600d816f0c22046c1a983a90bd219e48d388cd119e1f543e694e102c50076001801d004205bc2d3802d003605bc1d8858906920f4c2d691a7026a09d446688cf0c7e01d437287d522761f3408a84f727ba507c9d58f3b0b8602b433180070b221ef405794ac8043000c00e95d7005900760b78511003614fc2f285de800706241ed850b000616c400e80210b4a0ed41ff878500f90086285800301c2091c00e800309de00b41dc87850492581405d80d501fe3d1200ec0030b62142c1fe83f72bae13bc016824906c21404b1b85a501aa06e405d80c680070f6c01480032bca50243c0820f0cd61a6401095250a0219c40e182970b4a01cc0c88107026a07f47f58641250a0072039c67f03661bf480e402187660adc1ae95b10389000e01483b307b6008400182b706ba1fdc80a8be12b623ccc1cb818b039e1bd401280350356010c0ee85011d6a18d48df40038042127c064873f00520ecc285815b0ce200b41e98f030e9216241d888cd11a61f5489d874f27561b94001807305f216941588259049a2062001c50b005a127c06486711e06233489d93ab0cc60ec42c4874f0dca234c1e980210e7e00a41d9815b00060bf480e82b10b4a092c40c400386c6142c9d58663076216243a786e500520f6c00182e3022209042d28f31264a188c9e4925a8043127c335813b119e202c010833906ba0d8c33885010386549c09840218cd6127c09d88cf1016233489d87d511a60f5439f83b30a16056c17a858907624a54894874f0232045c15882b70dd61b9c40c867101d608dc11c8349004100a61d9850b022a00a424f812f025252cc335813b119a1f5494a82f4825304bc014849f019204541d983db0a161e14277929514ee04a409087d30dca23247818671056e0bdc16e813b0cd609045f0802482775594098412f8052127c06481150a160d7433880eb005a0f4cb4b4029abca1e041078fb50a0204bc174926b005204a4a33412f8f02566a088d54105ae01ca03ed5d709dd01c6a08812d001500e6284829f09c500b60388039005a01f40c440f78c56127c07580c90da501f63158671068201f437284230ce20f2c1a080eb0846127c99980c98b4204c203ec4230b3618ac338824501d616941f683a1287a581c40e402d805a00e4038818900fa0504203816f01ee53fc08882a70192130a088c01b0abd03de2d582a70b8901f603e953f02de054203ed53f05860d9c2cd82450dca22941d7801b0216075c3938f9102f23fcc09a85e9025e1882016c03900e2036c07b8683031219840b7815d0d0622941d786610b36036c09d802d0d3a1df4088954f073e0a8440e881f0c42126446482b30e7e1c24984856900f904462cd811082bb054409dc5db04760f9441a86190a81044606d813b070103de01c807101ee108c0c440f78036062408587410b3605bc07d80f701e60ebc0eb872706ce3d0c8528ecb02e212840a081351fe60444aa841418bf20a9c2d140bd88121012054c0a90176167201cc0710bee17541e885a9007205aa038c0710f021e1425985f707a216a42f2816a80e301c42fb93fb09de0f442d482b3030218dc1d4811b02b612cc05e83d30282192c0ae83850f42058c0b280ad016a1914313859e82bb0f442d484ef02825724325414189660f4c05e833d0566060431b83a9023605042cf83b502ba08cc0af81630fa6201c26c816b803611f20afc59f015a02dc136867d0c8905761d482b3017a12cc1e981410b3e056c1c281a90f42065c0b18165015a5434322414182b602d411a95fe80e344cc03841318036041a060d17d05dd01c6b1b80c101da01c40c0861a81db060402840718182049c12480ed00e1049e0c0851081db060405d4071818205040c08071046608d48d084e280e357d40c08527074e0ee407682a50536095c35e84e3032e066ca7f853f0e1201c43df8593267e1d74339867b0de2105c10286490d42075436780db04561344af440ed8492060428f87f3100e0604aaf80ed0a7e13642ef407187a61cfc19e82b31192201c4088071061e15a40ae815f02621db432a82868183050409386110492180425887d710061f3408d85a302d61b9499d857f0b261bdc378933f03e20c2c1bc80c1284606b20b5c3b92bed049e0a08249024e17142ce84b10fa6201caaf801b092e13642f34127828205ac09382a50b2d049e1dc8593267e1d7433980670182049a0b5c3ad0492058405d83b9056657f20a0c249077219c431181810b62142c159833d02360ea42c395fb2a4504f60b7924d02f20a0209dc01b073217642f285f8824b40a413084b91db5043e38381e481ff0d4c1ad85968053064c0f5802881f31e243c084b281b316a42e28511010a170a04dc09b031103262f2801b021502ee06486230176142a064c0b9016a147a052c2470d620b1204ac247012a4b0c05a8b7e813b02a41ab80b516e9013e20a804f227d) (ReplayFast.packedGroup 6 0x55c39c802b10fe14ec2b285388047008431586710796006427783a5075e000c00b83ef103e44ec40e88592cca156c2ae85850c4650c42d282990cd6005c00181f9047e042a00cc7490059005e001802311060f0400c84ef00ae16143119417023e01cc3a183e9002e19ac11d82c9064e1fa200bc023003213bc00180570b0a188ca0b8115004218ac06685b10dda0d2c1cf8017103e200489d82d506de1d32039c0030046008431585b106960e7c10680f680af0064001859509de16c437680210c56547446387a30006008c1e0962d06ee0cec00b849f022a19ac0bb80570bd900663a087490006165401180210c5616c41a588a5048a00b424f86e5079e0064026c5a10e0e4cca011c0210c5616c41cf8023093e006c03e81068047008c1f385a5004218ac2d8800306960a8c28094ff0d4a1fa427794910e021bb42ca8073020e3734026855b0b0a19c40db8623265e04b41be8395071602fc90580c280e7008c2d280210c5653fc27785b106961fa438086150ce201361e582b30dda1cf41cf87371b9a22ac3cf856310024c8c3ce402387da00860c08002803304dc441859503a60da427d81ef090e05142a7881b003100460cc856c801716442c483b10faa44ec0718169275615d44db4007800e008c0058d0310661732005c0110046001c2e6858b27d2001c01185cd0b7e008401180070b9a00040058cab0f663404008804d0dca162c5798095017601cc67d9465010a1f4c618953f119231dcab28cfd09f644fc027807f2cfa048407281cb059602aa039c0210046001c2e68001001632ac3d98d0100220134372858b012a02ec03980ad283e1f4c4648859018248e42bd94990a1a33f427b85a10e0e469c29b9179025a0b32060c4a52bb501ce13e8021800e008c2e6800b19561ecc6808af3012a02ec33193eb04ca30c43428cfa8023008c003800b1956173400887b31a0100460038023004230c42e6855119fa168404a800b19560134372858b15e602ec04293eb2856000467d86630fa613cc46491a71e0645e403981cf018215ec24180c7097a146400840c78f625942060c50511a1004692d92a9085a0042010c007004617342a88cfd0b42002c65580010042001c01185cd012a02ec8e28d0107622bcc46687d527ba086467d4021a34e3c0c0a09178801701343728023000e17345798095017603042a88cfd0dda1684383800b1a0204b42de92b9078630c414d80208183001c01180c11a0217342c587ac81831bb4026c0070046031c68087410b9a162c3b180c90aa213ec2bd86c701c201340608caa81c313ec2a886fb077e4fb420a84a3065503060648023000e17342a886c700e6025405d80c10ab60f4c09940c98046001c0638d01012a02ec67e80c910ce32ac1d4811b06a61c1c2d082bc8193001c01180c71a021e0c2e640c781c2032401180070b9a162c04a80bb0002031c67e84fb14ee045489f8525085a147424181fb2281031e04a80bb000e224445d88c9000216241d8802315e609d4ab2807318ee565caeb80c718610386003802315e6173404a80bb0aa233f499b8a772b2e575c45e835b022a30c4655831b17b503260118095000e2bcc9f7959101750086a088c76800f061404a8021000e025405d845b2bae025405d845b0236133c01683b904925814232846709e2025c05b80811cfa3a5cb1c9646800f025405d8785099e575c003409583060252063d1511955025601181810b99008e01195af018d008e011809519160a8458340c7825e04a401183eb0746032456583cd01c22c142e4829915b22ae4063947881c3008c064812f07d6471407040c9819201cc09783e3004602541508c8a81930a841a183cb004618ec64140c782ba06943568072804704bc9a3809500460a9c5834023812a04bc0119347160d008e09880c7233a025409780bb238a34a401185eb2bae32f2011c0951a3e53ec3ea881f0552008c5f7963100e5031e0978095268e311204ac12f0252054404a82a7018e0a8460440c7812a03240a883cf054e53c461e85f10c76046406340c981922c1404a82a7188502560648117012a32ec0a882a1055232245f683e504dd045e0978129079e04bc1f5811708bd057e3428666822f207440f88c9022d05761af841a812b04bc09483cf2a9e20741a5812f073e0fac0b086f90d0218bc2be855b012a02b436984f30d0a1c04954888b00fa042c0fd854a82a305440648b05025e04c405d81c908bd05460648b05074a0fac0a840c981920e8c09880ba81930fac064815180fa042a064c0c9025d05068a88072827710b40fd4131830604be003812f00e60acc1e5839f287a2074403854300361782097c46513260a9c10684568253060c05d411985420004154811922a257b45d2411998be2f14b188c16822f13848d3810a812b119c46483eb0ab6025468f93090e021c1c384810b05da01ca04ac0bb0b1234742be84670ef6219c65b8267012a1a02088c4ed25c103ae2b785c081c32bcc55c82991595025604a93888193163c3c186c2817702ec5b981850a7902ee05d8a8f2a7e0a845a540bb951e02be153805080fb168436e407380e6334c0c285fc80e717f4039807d11ee451a03ec0af16ce02ec67183a507d622f41f788210f9a207c3ea8ae70bfa16242e482a70ae244e404481671946309437280ad0cc6)))) (q (q (ReplayFast.packedGroup 6 0x3bd409590ea80b343ac2dd90f280930e1c97c403f805a18dc2b6800f009100a60c084e3053603b2005c0070052002c08880068017026c05e400780521a1c0c1800705420aa458f83a30016042c03e83e3177d002e343803f0051001e343802900b21a1c47a91c5000e2f8c5d9818302ea002c5ee94650fa62324419956517c9002e343802911ea060c0ba91c5000e2f8c5d984f300c216f43bf8be52aca002c4664061a38a057c32083e317c62ecc5f294a12aca1e644668339063206f2003c687005223d40c18175238a0f8414f808118fe068c63c80b728ca1f643eb87c30f9a01840858007020a036c0bf812d03c1001ea3287d70f3e1f4c46480b70d0e134400380d70efe48c4402866306b6219438396210e710186a02814301b6041426880070aaa10a40754059821600fe2a886c6805300a403084e9032100a601f88330d3a00a405e403f831e4b84343806100b206640778087030600fc0b940ef8aaa236202cc18f25c223d4343806101de52fc2f98f29010e09ac2aa886b0d6601620c7d2e10d0e015c1b58061031e064c0bc819b02161c9c0ca90a4810f015c1b5810b0e4e0654043419b8aaa11420ccc17f250a4a242aa818b10d5065e0808f62832b0a141548346832713440c7819309a2063c0ca80610aae065c2378427030648720cbc557083e11ba0cac4d100ae01da0c9c0f10d3901860c8809703260184041805706d601dc76281950b7a065c76081251d85065e3098424832b0dac763419386d6064c04b85bb00ae020c76341938d3a54fc05e406180c2064634e865f0179018603094f111e9018602b809709e601841b280770d0a22e40418ec51d86049476392dd1d81018604b84f3032201842de802080c3064435c8060832313cc0af96bf0c6619441b583dc831f0dac02b83f0831755bc93441879f363e5c0978fa082fb0144152850882f7169c37684b282eb2c8c14f8b4882e7493c95b84c8808f011c18a41718306000a0b5c60f0059056631a86d7251e598c39440eb81d615220a8d1ff02a103862ce8159189a4d1c0704159957616742c5816b0f06045c0d7807d188e15440ac808306123bf20b5c6bb189616741e7835902ae0fbc6238153903e13840a941699dfe442c09890f482b313d40ac41679cea39bc28c8e68824f030409341598aaa23e20abc5a10da9054621f84da828b10fc8f64141887e10e2003c4d5000d04f62278006826f113400341338896001a098c449000d04be22380068257111400341298886001a092c441000d048e21a8006824310cc003411f88a6001a052c1bf014904761f086c480a71e1402940e181c2573a08cd459065d045e3d9801681fb0e341cb40e38b12038a07cc421083103de306818e81cf14d4085933f0131020e041800680ef01dc73640a5814a3132072d59f2d750386153949681bf0d6409140d986b22bd201ec5bd265243640c385bb0e82141c43385570a2e1bc432c807b000e22bc1b68097007903361ac8156818f065423b80068187030408d81610152035406680c3018e0d4c78c40cd81820ea408d81610152058c3ee88c70fae200c06a933b22be032e038859e818f030c06340c98f0a5812063c0c102c202a406a83531e82146c79f40c382c2035405480c102360d842c08503081601c42b640b1818201c4376856c80e3030408d83b90f0a0ea40b187d70f9a0de40038593267e1d7433980670c8e3c7430f80c106a60ea408d81630fae200c37282d50f9a0de428d8521069e05647ad80df1e8d0126152859e801f068c007404780e2192a007c3b50182046c05895230fae1f3402386630cee1a0c33f80490db60d4c0ac834f00f2030c1b0800e8093011c12d86830cc603041da804900f2020c040800701865814327882e8187140c06195050ad90126060811b0162548c3eb87cd0091011e060811b0162548c3eb87cd008e01260248158816315f42c485870fb61912024c3530181011e0608353008e020c003864f00f20d8411781d9076a581441781a70f0a239402480c10236058409e83b507ae0304aeb864501f2192c2c384b101621f4c18388c92aca14d2023c083000e02041da824707ae03041d4811b02de058407f85030b0e12c43eb8803016208f406182d5032e09ac068804b008e3ec408184eb1f89030e37696370ad902c645c964b04d101261da83d70182046c0b78161047602c4b1786db01fe031c06188b904d201241cd819701020ac4ac585890ad9030e11d867f040e039c14a404984760ed48bf88b904d207cc856963900920c5c0958e8e818305bc06180c12a7e0c52063c685019503060b7924901820f54aaf85a6818705bc060924902c2557c2d383d307aa184418a94f12042504418e832301b10306924816f018216a41dc8785005a58142cb9637054a1712060c16f0186171406085a7003616b406396110fa5031e1d8816f283e4f7405695d30b85030e0b780c10b4e50ac3e988c90036469c2d640c1aabe492205dd56d262d02ae0f68106812b1bb428840879e8604048524077820603f479e407383ae071a02bc35b00ed00f601e934f1d821124845402b87ea03ec0808f0c8047021c003402188ea0494003401988e20474003401782de000e00180170d5e00642778671004218ac1d783cb074a0fbc40e882110b21f343cf80230036041c385813509ba) (q (ReplayFast.packedGroup 6 0x3ee08880fb1da6049476d413d8c6653ca07dc111026204f485e40db81b612f4086803301f60c92023c26b008d05be2a686350176090a0b5c1292235057e036916282ab1afc0794153a142423c09e8ec681430354050913682a3054486190bd025e43420a8c15121c204a48804151824a04dc876400391f2000a0a7c2ad000504b60968002828f49a400141418316000a01ec03d000504fe21b800282734fa4001412788e6000a089c2ff0005041e419800281ff09dc00140f38b72000a06bc0d7000503a61388002800b001400140d9a806000a065c557000503262aa80028187162c00140bf8f06000a05dc77f000502e60c18002816b1e2400140b1830a000a054c4ed0005026e272800280ff170400140778b7e000a039c5b7000501c62da800280db1634001404f8c52013a034c12f02663bca030c4e9000501662de800280a71544001402d8b76000a00ed1ab0005002e00185bd0006008426880588007002c001401b9e0a444409890fa8017006caaf800b0302007200dc3af001600b43a4816f06ce006c03980530ab2020c76395bf22aa4c5c022852904121f9c2e74053875e002c016874902de0d9c00d807300a605e4275822c80a70ebc005802d0e9205bc1b3801b00e64f54074816f00160d9c1d7802d0e92006c03985cf031204ac32784eb0b2a0ebc005802d0e9205bc1b3801b00e6014c03083c1109a05dc0a393d32a9101860b7800b005a1d2400d947b248a0d9c1d7807302560184005947b14e213ac0168749289253c434540618256193c27585952a4a1a8c2638575224614ac230815480a713ac0b68077017d013e0a88140808f06ec08680e08073026c0304033807200cc58740398006061406c8af5079e00e4574818315220e8c0238adb0df2156c369870105da1e9c08540478006060c548818515ea011c001818515ea060c54880d9161a16241e783a3000617fc2b881150dca44fc0ab80988073000c0c18a91030a2bd40198b0f00722c34396849d103e16842708106807300e456d8003030a2bd40198b0f03062a44023c7410c4a041c03f84870df613ec2a88549009e07ea01cc003030a2bd40198b0f03062a441a083cb07461be42ad87090da500ce1f484f90005005e84f80171dce020c0a7800321e63f3c2dd8519013643aa00bd09f008e43cc0198fcf02963ff403691e525ee010c0228f4f2096430430382c720aa1f944188017000616ec875848f0225005e00b85bb020243aa00bc039002e170c05c88830b8900ce879809700824c5c28c9299002601bc8608f99258241f47a780f3213e000c02985bb21ee43ac111848f0066412a029d0f3000604dc34a404984d600a2023c1e90046025c773403f86a61bb4001804715ea161441488c10f3e0dcc01f8736808f0d4c37680032b5e2bf499b8183151900fe42f870115ca2bf43bf9414805300fc0148ac30efe000a014c03f000600a43c18ac0805300a455b83cf06b2000c0158107074a012201fc029156e00ac0838003007e2b0489e8359008e2b0c1e7804982a60fba023c003105a2ad40a9943c807f00a4015810702e22adc4338ab3000601440348ac3079e18bc22a8aba8057000c0158185156d00ae00188331586000c0c1862500a100a60c280028023094c735400f8bf6067a005c00f2abe002a007c00b001e0d8400880f103a258bc9a6837b0092090409f81392c0a009435c8792802301c4005800f0056005c0c080290006068c06180a901aa049c01c801b0752058c3e988c9002213ac32786cb0d1a014c023817b013216842544011800600e42ac80831e3602ec73a400f801606040148003001e005c00580ff030200a4001812700720ea40588249002200fcae887d710061bb416a40b1802e002c0018127030200a406180a901aa02c415295d7019500ae00581810052000c331802b00e202d41dc859304921e143ae86e5018502d601f803908b9004609395d70022167a015c00b030200a4001800f000600ac00581810052005c09383a9016a02a4aeb867c816b00ac0058017030200a400181270072058c3ee88c700e2457c2cf83b9019101c600581810052003c001402b8006002c00b812706a6002c0c08029000602d414d8039002e091c0af800b030200a4001802b00e2011a015c36101e2074416c802a82bf0d8400180d5055e092425680471f7e03c407d8f6e8017002c00181b52bda101a096c58b0aae1464282851705c101de8aa8076825706040c1800b8016000a026c8c515f900e6026803880c30184867411380761072088d0c31dd204ac870410598b258c467c40e181c230ca077c30506d903b676690a70262427a075ce95025e3a42060c2f31a1502f60428c78816f3be409890ee8137026c09281311dad026e773813d218102561d183a100a1021e7ad911709224402040cee902263be2026c11b018100e60c48003007200a4af2801c807300a401684e302de1444014861b0dda00e438581f5094e0dca01cc01b02d500a60018029007254fc0be40298036177c00183610052138c078941103a20fcc0b78283027e04e4149828f0e02144412080250a7e1a343c985a10c821d9446783530a8900a613980292abe0132014c003041600a2026c53f07aa006c2ef87850c6e020400b8095009902061a980170a21016601085bf1dfa0164099911a80c3) (ReplayFast.packedGroup 6 0xd4022801300724bbc28c8017014a442202ac171006900e601c8034807b00d43f88039808a05c2009c02d006a4e4c022802f012e02440f4801300de01c404d81730fe210c407381350c2e447c879908320ca40bc89087eb236206843028f6525823f5201ac035005a00e477380f3001100e601a803d00721464131403d807204c401a802f0a3200f2027d4f3236e13f4185403d82923f3a01ac0a902e900be017803d200500be02a802f1fee370c98e9006805f00bc20884d1021900be02a806d0912019c20884d11b8601a4751802f1ffa013c8068633260211fc8db8609252200d407c86d92022403c3168603208a4a4c0a2404f80ba01542448103009d01a602a806708d60362033c4d101ae04da02ac0d700aa3a8c0988ffc80ab035c2688ffd021a04bc97a9008807b00b4803402b80221b440968505095d009e256965c803b05ec040401b82da0d32008c0b702a1002600480b10215002600e80110012025c05480c30036198c0439291004e089410e864d0c921acc03d84cd09fa01ac94c80b125ee4c5c295817900ce1b5c0ac86f50d160ccc4418815027a14c409a843b0111009e008801b010e02a400e80c3016e04e200dc011001202e447980810022030c00480b911e6006c00e80970152063c111864d0c921b34185842109fa02a43668009002223cc135801d0af6131402f8577005209440c3401d8172002400892f5008a0244061868f0cae006c02c80a90da1004600480a9249e01ac94c8045003900260d18009015203f407d400980121834013801f0c9210842828010804f002430684250186006e09c8019810e0202008c0c30a2e0014008857a800b042c002809880230024306842500b202a4b1f8009003e121403d860d084a016432485170fe21044054801100320e24371810700121834212805925de02a43f880110d6613340bc801f0a2e009c07b84110e4e082c0a682630436006a00cc6b30cc600cc23c80c3005256940028055022e00f4160937d0b0e100a008c01104d600aa004c0a90042006400f85050a2e030c03480ed236e15ec24280590fe208ac11880a90d9e184c07a80930d4e002444e831f1fbd01a60548021003214640758505003e01a47758e31236e1fc40a482310456016403b91d101e901a60548021003214140998d4d00d246dc3f840698152008400c8517023e007c118822b0e5e01a477a831f01761c9a00dc1e9044e006c180836701b6045c345401b8262048c75f902f0fd61fb48d8885309be006c0b38e6b0c0a39e200dd1b1031a006c7458eb11d32042498c80b30ca9006e127906126323c1a008c01b05e204c41288010832305fc817418f815202da0c5c3591965062605c8b6081f711bc07d40a5825e446a04ac0a506b202520b9c05302e5061e88890fb024a436a0c2d391273e1c8a0c1c0bb01ad05f62c48585171d022666a8ced16d20224675416b88da2a320b4d0f302d64352024c1bb0091047e0b4811f026604bc778411f9dc6047c873417b81f60f640104157842a02840684095812a055a0accfb50d4605620bbd0ff222a04c478440ed81da04c408f8e2281db35440978d4a80ef01dc076412780d603fa05bc127016d007697b801c826f400c09b9008827b3fc47f781251fd902de02c80b680ef01dc7fd811f1ff104360868ffc825305f40949097023e426a094c1330262428a075c0eb02523f340988fd0825303ac0bd811f1f95049e02c813d024a04dc87b40b7824e02dc88640fd80b200e200fc059005a007c0658097007103861ad82de803f016400f40238046020c070401f8162007a076ce9f1d4204bc74e4077826204cc800401f805a032c00f836d115e025c076401f803e1464282807706d603f48db4077803e01dc28c85050a2e0adc09482fd2b423cc2094c38d236d03be0778177030a04c478040efa21a43ac0998ef4803f01dc02985190a2e032c3f8812906da0dac0778867003e0ef40858183012e3c0477a8185825e05da0c1c02301062ab4019802b010a2a0a094c0cb012e04a20becec51d8604bc76440778a32145c06580970c1a19442ee863300ee1fc40be8129825a04a20bec36d06d6219c00f868b0d9904f609390c1025e435a094c8af01d902de09490ea80ef10ac065813d0ca1006e05b807702fa04c400d9102816f01dc87280b70037016400d417d80ee3bb40be80b680ef00b403b911e830301b4109417f90fa18120bec0591e0903ae0758e9280d301a4772811f21d105ee099812f1d2505de87b811f1dcd05d68848efd026243ca044c3cf011104367fb8125200503d63098430807f2bec01f8ad681c32a0c55786251545021e35f808681b70dac2318366810f01dc02c81510d1e002a040c07700b2036c08687f10102002c04380e102f604bc0ba40e1821a01147a8910301ba095413580f50051036e0bb80db02fa01dc02c8033064a02d407082231d4d05f606d8177006601dc02c8151008a03d694c832481b705dc019807700b2036c0a8804502f603d494c818682f73d340978f5a81b702d40bb803300ee016497a804701b60404021822329c63c420bbc07700b203ec3f880b501c1020697a87f100ee016404081771ea20374881825504d6020c0144177816e04c42488f4c82eb124487740e1837609ac070417381860c220b8d29901fd044606c86b929e5))) (q (ReplayFast.packedGroup 6 0x1402c83830001005e0018005001a14d405a80b900360f54354801915ae32b400b8b568033001405c800f00b2000401380070152069400e85b30032028c05086b50995007605c8005016a003c00685350006006cab288cd000e069492e8b750b0a0eec467880b22760f5413583890cc61d443a583710dca150c17b835f16c9006600280590002009c0548018803702e4007800500b202d400080270306001c0548afd16fa342caeb8265196a198c0d2815700a9006610a80d0802f001400685350b42000401383b127ba09943e9866311924c4c026400f80060014006853500b202fc05a80010306003c61d8c392aca23343ea80b900a2507c1c18008801f003c14d8002801f000c002800d0a6a016405f80b50002060c57e8afb07aa00c405c803307062a32001c005001a14d405a8059017e00040018ac915f600fc05c83e5151a01841c18029010a00ca001c005001a14d405f80b50002060c0038017000632046038c7f01722d24aeb8c5d034a057492e81192c15000e00b800500b202fc05a8001001e30e405c80510706000a007c00d000a016405a8001004e060c00381e900321c9c0fb911905561fe48d8801b058606940079062803700040c1800d0e4e001402c80b5102a0d9c8544019ac62001a00bc001004e005c353801f29e200040028247017e02d40c180191a2e02e412e4019800a003429a870700b202fc0008027030602a40698185032e00b200bc00500b202fc05a800118fe02e45a48383017900460008027000a01647b080a902024412006c00d0002009c002805929c900360028001000e0234034400b8c4a2c6a004c001030600ba002c0d7000302c400380a90032030c00283391082037c0e782b7259a000403f80110aea00d407d800b0d7e0024053801b23760122004c00101520502000c00506720064420800100ce037c00480a900b200ac00b8041009d001600c800d00ce002400e8059000a05e400381e91f32427c18e832120fa178c87f401d801a0f840088575003a01b4aba803580ba024200ec00d002215d405480c300fe0004033800907c2006400386bf003a00e40af8481085a4b9c01e839300920afc1108217065900760039099044a0072008c0a90186221c03f83e1003200d4aba92f701220044022865b010d004600380a90092080411187f1002100d605485ef0015003608380c300320004054800d00fe010c206872702e6450407d800b006a05543f884250091010e0748107003202ac00490f1001b016402987270156003200cc083017201bc025801911e6049c97b4019808603fc00c404380b202a40359299262e0114021928b010e011a025c06f00b202a4072806f00b202a438b8001017201c40258885243901c602c80a901f501be054800502f215dc2898354805f0254017406d8152002c0774047897a011a01ac4fb006901a6064885480cf014c3634063804e194a030c26f000d017e065828a80bb030c9c34057aa52001a02ad50f000d013605486ca80831934003403d80f6001a01dc6852302001a01cc0a90222054200ec00b0d7e02a400e403787d60d2c0c5402f813a05ac019402d8e0e441a013c64f000d000e061806101e20f9400386a72a7e000ca238f7500e90096291813f09fe5712006c02d000a00348f28176800f001c35380a92935007e05483f8800f02c4003801e804702a417995d90d0a30e2010c0c11a2d007e00f8021004600bc09580a9000600945468afd15922bec1ea85890e7e056c09580a90186009c08582f30b42469c01990ad119a0ca47a8913b01c64eac27b848a804b04ac0128a87053a2a0a012c02f0042009c0858625004a2aba013c0c309f6023a010c02301c200bc00f8037004e2abc0108a9c806f2bf4564802187aa02a401b810b0f3219040104037815200dc06b40278256009c14e8a86804f008c054801f01ae009c085803785122152013c02f0c4a0092011c02f004e016401b8097025600e4011956f012e02a49c1803b02de0ccc1738721115e4b4c0a9403b812e02a41b5836d07c220dc39092d301f500e604b80a9004100de04b812b00b200dc011c10b0012008c76d4037812e02a40a1836b00ae05e4ab78128806b057c09d4027812e02a4013402f8152060c05d8097004f007c0ba4025900a013200dc04b013d004e046808b0049001600d8013000a00b40b4401b802600b401a8097044a018c01a80970446010494c92af0026001401a802d21e6044c83290831f46415c12f8247049e447c0138f648027001401a802f012e07a40098223043a089401e931700d6006c01b803880374c5c03590eb219e037483f8f9f20ae091c127801b1eb100de01b90c120f63e543189160806f0494825907d002e3e64303803b0606122401b91d50fd500f601a809700260894002802f0fc200e40a58fcf024a3f2201cd09f024a4252009c011000b00f401a8013259e011404b8091253201bc002822500aa00e428c805c80ab00d4022861700aa10c201cc03920963f3c83e8f9921fa017c87b4039807204bc7cf8fd320fe444c06e805f82fe484a01cd1251f4a42148358fd70c0a18c48344005802603cc01c8035008a02440379299007a004c967802f00be017428b80050fc204d40338f711f9e3ef4090916080cf052c84f90b7032241da02ec035008a4a6400981468073) (q (ReplayFast.packedGroup 5 0x2dc4883813502060332009c005016a00040c183c900c20462004c005001a14d405a80d500120044007800b00060014006853500b200040138183000e0d6479f8f5b06be1c9c7b1833703b602ac39795968023000c00583a5002d003e001800b074a0014006853500fa004405c800e80230d64001400f800a016403980bf0002009c054800f083e031c0c085f505a20092007c013001e0042009c00b0002060c0be8003074a0f341f7881f227620a4001800103060a845714011801600040c18b552bae319a007c00f000600040c18007198a2d8c571863b00ca0f2cb188ca8801f002c000818302fa0014001800d0a6a001caeb805b15320cdc153963100a1002e0018005001a14d405f80010306001c005800f1636334405c8b9b002234cc2c382a1054e00540828c9e8023001405f80010306003c0058cd1000602e45cd811b073e02a401b8059004e107c06380790ac20f34a788c9e801f002c0018005001a14d405f87a70c4a0622005c003000a02fc00081830022002c007801d0026006400d4013800a003429a8001030602fc00e8011001e002c02c800701521c9c67c810f026a40140bc946b00be004c38b401d80060044002800d0c4a14d200cc007056e0d7c966800d000a00048ba831b00c61a1401d850f1fc222e40af811c8023001405f801101722a5a008c00300320f3c002800d0a6a1684003835900fa1c1c153933306e20e7437295e7003a0d7c15b80cf22ea00440b68050803b001405f80b916dd006600280bf0002060c05c8b9a801f000c00280bf0002060c00383a30016003c3ea881f287a0a8400c8c9f19f258c400dc2a718b100660018017800a003403e85348017000c002800d0a6a02fc00081830015003e00183a302c200140068535017e00040c1807d0f95000e002800d0a6a02fc05a80010306001c001800f002e2bec68b956507aa233446787d5101602e45bd80191966006c68493dd02ca0dc408a85430636336a00dc017000a02d405f8019196600040078059004e001c054868500aa031420f805f0026031a00cc005016a005c05f800d0a6a00040c18d1701722dec0019565119a1f5457d800f048e016433684b1023634240b180ad0045005e00780170d0a50fc0078001002e018c3468489000609cc002800d00b202fc05a8183000e02a400c81a50036057492e811903ee23343b380208037006400780170d0a000400d86e5029d006e002800d0a6a000c05a800103062df4ab288cf0f3e1c1c007868500aa031400393f9034a00ec031873706e60ce45b293f7259a3f8408e4019800600140068535016a00040c1801916fa1aa45ab4019802e) (ReplayFast.packedGroup 2 0x1720044005800500b2000400380090706000c0008183015e2a62003c011001e002c00180010306001c006815d00ae2a641508b54801b0014006853500060d640078007034a004400583a500b200040c180a90e4e004c1f7881f104249743e68a9906a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41477 : (runProg 6 (evenMask 217) (s41477,get4 s41477 0) p41477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h44 h60 h64 h72 h76 h79 h80 h99 h103 h106 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s41477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,Z7371,(R u1 Z3 1)⟩,⟨(R u24 Z1001 24),Z4495,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1659,Z5417,Z1659,Z1659⟩,⟨(R u49 Z2529 49),Z6524,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u12 Z158 12),Z3771,(R Z7616 u44 44),(R u12 Z158 12)⟩,⟨Z1186,Z4732,Z1186,Z1186⟩,⟨(R u109 Z1905 109),Z5541,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2774 120),(R Z6739 u99 99),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4026 u72 72),(R Z7797 u44 44),(R u24 Z369 24)⟩,⟨Z1360,(R Z4862 u72 72),Z1360,Z1360⟩,⟨(R u109 Z2121 109),Z5715,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,(R Z6873 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z4322,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u29 Z1478 29),Z5151,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2332 45),Z6132,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u120 Z3299 120),Z7089,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,Z7512,(R u65 Z31 65)⟩,⟨Z1030,Z4532,Z1030,Z1030⟩,⟨Z1750,Z5442,Z1750,Z1750⟩,⟨(R u49 Z2576 49),(R (R Z6576 u44 44) u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3825,(R Z7705 u44 44),(R u65 Z226 65)⟩,⟨(R u24 Z1209 24),(R Z4787 u72 72),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1954,Z5587,Z1954,Z1954⟩,⟨(R u120 Z2820 120),Z6773,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u106 Z495 106),Z4139,(R (R Z7831 u44 44) u64 64),(R u106 Z495 106)⟩,⟨Z1396,Z5076,Z1396,Z1396⟩,⟨(R u106 Z2182 106),Z5774,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3045,(R Z6931 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z906,Z4367,Z906,Z906⟩,⟨(R u29 Z1502 29),Z5315,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2394 45),Z6204,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3337,(R Z7152 u44 44),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R Z7533 u99 99),(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),Z4572,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1819,Z5468,Z1819,Z1819⟩,⟨Z2628,(R Z6640 u44 44),Z2628,Z2628⟩⟩,⟨⟨Z281,Z3876,(R (R Z7740 u64 64) u99 99),Z281⟩,⟨Z1304,(R Z4811 u72 72),Z1304,Z1304⟩,⟨(R u103 Z2007 103),Z5620,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 Z2878 120),Z6829,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u79 Z556 79),Z4170,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u12 Z1419 12),Z5100,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2219,Z5968,Z2219,Z2219⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6989,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z936,Z4416,Z936,Z936⟩,⟨(R u93 Z1534 93),Z5340,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2482 u111 111),Z6288,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3393,(R Z7241 u44 44),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,(R Z7549 u44 44),(R u1 Z100 1)⟩,⟨Z1139,Z4620,Z1139,Z1139⟩,⟨Z1859,Z5512,Z1859,Z1859⟩,⟨Z2731,Z6704,Z2731,Z2731⟩⟩,⟨⟨(R Z323 u39 39),(R Z3992 u72 72),(R (R Z7769 u44 44) u99 99),(R Z323 u39 39)⟩,⟨Z1343,(R Z4836 u72 72),Z1343,Z1343⟩,⟨(R (R Z2055 u39 39) u56 56),Z5667,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u113 Z2939 113),(R Z6852 u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z671,Z4273,Z671,Z671⟩,⟨Z1444,Z5125,Z1444,Z1444⟩,⟨(R u45 Z2300 45),Z6036,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3209,(R Z7019 u44 44),Z3209,Z3209⟩⟩,⟨⟨Z984,Z4451,Z984,Z984⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5368,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2513 113),(R Z6416 u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3489,(R Z7311 u99 99),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R Z7387 u64 64),(R u65 Z19 65)⟩,⟨Z1005,Z4508,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5421,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z6540,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z164,Z3794,(R Z7632 u64 64),Z164⟩,⟨Z1193,(R Z4755 u72 72),Z1193,Z1193⟩,⟨Z1924,Z5549,Z1924,Z1924⟩,⟨Z2780,(R Z6747 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z408 1),(R Z4042 u72 72),(R (R Z7802 u44 44) u64 64),(R u1 Z408 1)⟩,⟨Z1374,(R Z4870 u72 72),Z1374,Z1374⟩,⟨(R u106 Z2166 106),Z5723,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u60 Z3006 60),(R Z6883 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4331,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1485 93),Z5159,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),Z6148,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u120 Z3310 120),(R Z7094 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,Z7516,(R u1 Z36 1)⟩,⟨(R Z1037 u88 88),Z4546,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1754,Z5448,Z1754,Z1754⟩,⟨(R u49 Z2587 49),(R Z6592 u99 99),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R Z7716 u44 44),(R u65 Z239 65)⟩,⟨(R u24 Z1218 24),(R Z4793 u72 72),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z1962,Z5597,Z1962,Z1962⟩,⟨(R u103 Z2827 103),(R Z6797 u99 99),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u106 Z505 106),Z4144,Z7846,(R u106 Z505 106)⟩,⟨Z1404,Z5082,Z1404,Z1404⟩,⟨(R u106 Z2186 106),Z5788,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z3049 u124 124),(R Z6950 u99 99),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z922,Z4377,Z922,Z922⟩,⟨(R u29 Z1506 29),Z5321,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6220,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3352,(R Z7172 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R Z7537 u99 99),(R u65 Z67 65)⟩,⟨(R u24 Z1096 24),Z4587,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1825,Z5476,Z1825,Z1825⟩,⟨(R u120 Z2661 120),Z6656,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z291,Z3880,Z7744,Z291⟩,⟨Z1322,(R Z4815 u72 72),Z1322,Z1322⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u111 111),Z5641,(R (R u103 (R Z2025 u99 99) 103) u111 111),(R (R u103 (R Z2025 u99 99) 103) u111 111)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6833,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u12 Z567 12),Z4183,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5104,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R (R Z2237 u99 99) u111 111),Z5992,(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,⟨Z3158,(R Z7000 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z957,Z4422,Z957,Z957⟩,⟨Z1553,Z5347,Z1553,Z1553⟩,⟨(R u49 Z2494 49),Z6364,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3432,(R Z7256 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3737,Z7555,(R u1 Z104 1)⟩,⟨(R Z1143 u88 88),Z4687,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1863,Z5521,Z1863,Z1863⟩,⟨Z2751,Z6714,Z2751,Z2751⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z3999 u72 72),(R Z7774 u99 99),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1347,(R Z4840 u72 72),Z1347,Z1347⟩,⟨(R u103 Z2061 103),Z5675,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u60 Z2950 60),(R Z6856 u44 44),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4292,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5129,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2305 45),Z6064,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3234 u64 64),(R Z7030 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z989,Z4466,Z989,Z989⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5376,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2517 113),Z6432,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3498,(R Z7323 u99 99),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R Z7397 u64 64),(R u65 Z23 65)⟩,⟨Z1009,Z4514,Z1009,Z1009⟩,⟨Z1712,Z5429,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6556,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3800,Z7691,(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1198 u88 88),(R Z4759 u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1940,Z5557,Z1940,Z1940⟩,⟨Z2805,(R Z6755 u99 99),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z447 65),(R Z4047 u72 72),(R Z7811 u64 64),(R u65 Z447 65)⟩,⟨Z1383,(R Z4889 u72 72),Z1383,Z1383⟩,⟨(R u106 Z2173 106),Z5742,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3018,(R Z6894 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4346,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1490 93),Z5178,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6168 u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3319,Z7126,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R Z7524 u44 44),(R u1 Z40 1)⟩,⟨(R Z1041 u88 88),Z4551,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1761,Z5454,Z1761,Z1761⟩,⟨(R u49 Z2591 49),Z6608,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z250,Z3862,Z7725,Z250⟩,⟨Z1254,(R Z4799 u72 72),Z1254,Z1254⟩,⟨Z1968,Z5603,Z1968,Z1968⟩,⟨(R u103 Z2833 103),Z6802,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z520 12),Z4151,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1409,Z5088,Z1409,Z1409⟩,⟨Z2209,Z5810,Z2209,Z2209⟩,⟨(R u60 Z3056 60),Z6955,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z926,Z4384,Z926,Z926⟩,⟨(R u29 Z1510 29),Z5328,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2472,Z6244,Z2472,Z2472⟩,⟨Z3372,Z7205,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,Z7541,(R u65 Z71 65)⟩,⟨(R u24 Z1108 24),Z4600,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1834,Z5497,Z1834,Z1834⟩,⟨(R Z2678 u124 124),(R Z6672 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z295 u72 72),Z3885,(R Z7748 u44 44),(R Z295 u72 72)⟩,⟨Z1329,(R Z4821 u72 72),Z1329,Z1329⟩,⟨Z2030,Z5652,Z2030,Z2030⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6840,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4188,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u60 Z1428 60),Z5110,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u106 Z2269 106),Z6008,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3182 u64 64),(R Z7009 u44 44),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z967,Z4428,Z967,Z967⟩,⟨(R u29 Z1564 29),Z5353,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z6380,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3439,Z7266,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,Z7580,(R u65 Z125 65)⟩,⟨(R Z1147 u88 88),Z4702,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1867 u99 99),Z5527,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R Z2757 u56 56),(R Z6722 u99 99),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z4006 u72 72),(R (R Z7780 u44 44) u99 99),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1352,(R Z4848 u72 72),Z1352,Z1352⟩,⟨(R u120 Z2068 120),Z5696,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u106 Z2978 106),Z6860,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u80 Z711 80),Z4306,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1469 29),Z5137,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z6080,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3258 u111 111),(R Z7052 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z993,Z4470,Z993,Z993⟩,⟨(R u80 Z1638 80),Z5384,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2521 113),(R Z6448 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3506,Z7345,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,Z7493,(R u65 Z27 65)⟩,⟨Z1023,Z4519,Z1023,Z1023⟩,⟨Z1735,Z5434,Z1735,Z1735⟩,⟨(R u113 Z2557 113),(R Z6567 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3816,(R (R Z7698 u44 44) u99 99),(R (R Z193 u72 72) u76 76)⟩,⟨(R u24 Z1203 24),(R Z4767 u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1947,Z5576,Z1947,Z1947⟩,⟨(R u120 Z2815 120),Z6765,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u12 Z470 12),Z4130,(R Z7821 u44 44),(R u12 Z470 12)⟩,⟨Z1390,(R Z4897 u72 72),Z1390,Z1390⟩,⟨(R u106 Z2177 106),Z5755,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3041,Z6906,Z3041,Z3041⟩⟩,⟨⟨Z894,Z4352,Z894,Z894⟩,⟨(R u93 Z1497 93),Z5186,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),Z6184,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3328,(R (R Z7144 u64 64) u99 99),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,Z7529,(R u1 Z44 1)⟩,⟨(R u29 Z1057 29),Z4556,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1788 u39 39),Z5462,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2612 113),Z6624,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z263,Z3868,(R Z7732 u64 64),Z263⟩,⟨(R u93 Z1286 93),(R Z4803 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,Z5612,Z1974,Z1974⟩,⟨(R u120 Z2871 120),Z6810,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u79 Z550 79),Z4156,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1413,Z5092,Z1413,Z1413⟩,⟨(R Z2213 u44 44),Z5862,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6964 u44 44),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z931,Z4403,Z931,Z931⟩,⟨(R u93 Z1530 93),Z5334,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2478,Z6264,Z2478,Z2478⟩,⟨Z3382,Z7212,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,(R Z7545 u64 64),(R u1 Z90 1)⟩,⟨Z1127,Z4614,Z1127,Z1127⟩,⟨Z1855,Z5508,Z1855,Z1855⟩,⟨(R u113 Z2713 113),(R Z6688 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z299 u72 72),(R Z3979 u72 72),Z7761,(R Z299 u72 72)⟩,⟨Z1336,(R Z4828 u72 72),Z1336,Z1336⟩,⟨Z2048,Z5658,Z2048,Z2048⟩,⟨(R u113 Z2927 113),(R Z6848 u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4262,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5117,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6024,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3205,(R Z7015 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z971,Z4446,Z971,Z971⟩,⟨(R u93 Z1581 93),Z5362,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),Z6396,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3455,Z7285,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z7589,Z141⟩,⟨(R u24 Z1155 24),Z4707,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1871,Z5533,Z1871,Z1871⟩,⟨Z2769,Z6728,Z2769,Z2769⟩⟩,⟨⟨Z360,(R Z4014 u72 72),(R Z7789 u99 99),Z360⟩,⟨Z1356,(R Z4854 u72 72),Z1356,Z1356⟩,⟨(R Z2107 u42 42),Z5707,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2990,(R Z6864 u44 44),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4314,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u29 Z1474 29),Z5143,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2325 109),Z6096,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u120 Z3292 120),Z7085,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z997,Z4478,Z997,Z997⟩,⟨Z1645,Z5403,Z1645,Z1645⟩,⟨(R u49 Z2525 49),(R Z6508 u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3546,(R Z7362 u99 99),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R Z7376 u64 64),(R u1 Z4 1)⟩,⟨(R u24 Z1002 24),Z4496,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5418,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6528,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u12 Z159 12),Z3773,(R (R Z7617 u44 44) u64 64),(R u12 Z159 12)⟩,⟨Z1187,(R Z4752 u72 72),Z1187,Z1187⟩,⟨(R u109 Z1906 109),Z5542,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2775 120),Z6740,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4027 u72 72),(R Z7798 u44 44),(R u24 Z372 24)⟩,⟨Z1368,(R Z4863 u72 72),Z1368,Z1368⟩,⟨(R u109 Z2122 109),Z5716,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3000 60),Z6876,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z4326,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u29 Z1479 29),Z5152,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2333 45),(R Z6136 u99 99),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u120 Z3304 120),Z7090,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,(R Z7513 u99 99),(R u65 Z32 65)⟩,⟨Z1031,Z4534,Z1031,Z1031⟩,⟨Z1751,Z5443,Z1751,Z1751⟩,⟨(R u49 Z2577 49),(R Z6580 u99 99),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,Z7706,(R u65 Z227 65)⟩,⟨(R u24 Z1212 24),(R Z4788 u72 72),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1956,Z5588,Z1956,Z1956⟩,⟨(R u120 (R u103 Z2821 103) 120),(R Z6778 u64 64),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z502,Z4140,Z7835,Z502⟩,⟨Z1400,Z5077,Z1400,Z1400⟩,⟨(R u106 Z2183 106),Z5778,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z3046 u124 124),Z6946,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z907,Z4368,Z907,Z907⟩,⟨(R u29 Z1503 29),Z5316,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,(R Z6208 u44 44),Z2435,Z2435⟩,⟨Z3339,(R (R Z7157 u44 44) u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R Z7534 u99 99),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),Z4583,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,Z5471,Z1821,Z1821⟩,⟨(R u60 Z2648 60),(R Z6644 u44 44),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z282,Z3877,(R Z7741 u44 44),Z282⟩,⟨Z1307,(R Z4812 u72 72),Z1307,Z1307⟩,⟨(R u103 Z2013 103),Z5623,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2880 120),(R Z6830 u99 99),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u79 Z557 79),Z4171,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u60 Z1420 60),Z5101,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2225,Z5976,Z2225,Z2225⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6990,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z941,Z4418,Z941,Z941⟩,⟨(R u93 Z1535 93),Z5341,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),(R Z6292 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3395,(R Z7247 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3724,(R Z7550 u44 44),(R u1 Z101 1)⟩,⟨Z1140,Z4674,Z1140,Z1140⟩,⟨Z1860,Z5515,Z1860,Z1860⟩,⟨Z2734,(R Z6708 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),(R Z3994 u72 72),(R Z7770 u99 99),(R (R Z324 u15 15) u39 39)⟩,⟨Z1344,(R Z4837 u72 72),Z1344,Z1344⟩,⟨(R u103 Z2057 103),Z5670,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2942,(R Z6853 u99 99),Z2942,Z2942⟩⟩,⟨⟨(R Z692 u16 16),Z4274,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1450,Z5126,Z1450,Z1450⟩,⟨(R u45 Z2301 45),Z6048,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3211,(R Z7020 u44 44),Z3211,Z3211⟩⟩,⟨⟨Z985,Z4452,Z985,Z985⟩,⟨(R u93 Z1592 93),Z5371,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2514 113),Z6420,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3491,Z7312,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,Z7390,(R u65 Z20 65)⟩,⟨(R u24 Z1006 24),Z4510,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5422,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6544 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z177,Z3795,(R Z7688 u99 99),Z177⟩,⟨(R Z1195 u88 88),(R Z4756 u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1934,Z5550,Z1934,Z1934⟩,⟨Z2785,Z6750,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z434 65),(R Z4043 u72 72),Z7805,(R u65 Z434 65)⟩,⟨Z1380,(R Z4871 u72 72),Z1380,Z1380⟩,⟨(R u106 Z2170 106),Z5724,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z3009 60),Z6887,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4332,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1486 93),Z5160,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6156,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3313 u124 124),Z7099,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,Z7520,(R u1 Z37 1)⟩,⟨(R Z1038 u88 88),Z4547,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u106 Z1755 106),Z5449,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2588 49),(R Z6596 u99 99),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3859,(R (R Z7717 u44 44) u64 64),(R Z244 u77 77)⟩,⟨(R (R u24 Z1223 24) u56 56),(R Z4794 u72 72),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z1963,Z5598,Z1963,Z1963⟩,⟨(R u103 Z2830 103),Z6798,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z506 u76 76),Z4146,(R Z7848 u64 64),(R Z506 u76 76)⟩,⟨Z1406,Z5083,Z1406,Z1406⟩,⟨(R u106 Z2187 106),Z5805,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3050 u124 124),Z6951,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z923,Z4378,Z923,Z923⟩,⟨(R u29 Z1507 29),Z5322,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6224,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3357,Z7180,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3674,(R (R Z7538 u64 64) u99 99),(R u65 Z68 65)⟩,⟨(R u24 Z1099 24),Z4588,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1828,Z5479,Z1828,Z1828⟩,⟨(R u120 Z2666 120),Z6660,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z292,Z3881,Z7745,Z292⟩,⟨Z1323,(R Z4816 u72 72),Z1323,Z1323⟩,⟨(R (R u103 Z2027 103) u111 111),Z5642,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6837,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u12 Z568 12),Z4184,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u12 Z1425 12),Z5105,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R Z2238 u111 111),(R Z5996 u99 99),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3179 u64 64),(R Z7001 u99 99),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z959,Z4423,Z959,Z959⟩,⟨(R u29 Z1554 29),Z5350,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2495 49),(R Z6368 u99 99),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3433,(R Z7257 u99 99),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R Z7556 u64 64),(R u65 Z115 65)⟩,⟨(R Z1144 u88 88),Z4688,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1864,Z5522,Z1864,Z1864⟩,⟨Z2753,Z6717,Z2753,Z2753⟩⟩,⟨⟨(R u103 Z342 103),(R Z4000 u72 72),(R (R Z7775 u64 64) u99 99),(R u103 Z342 103)⟩,⟨Z1348,(R Z4843 u72 72),Z1348,Z1348⟩,⟨(R u120 (R u103 Z2062 103) 120),Z5678,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u60 Z2957 60),Z6857,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z696,Z4294,Z696,Z696⟩,⟨(R (R Z1464 u76 76) u124 124),Z5132,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2310 45),(R Z6068 u99 99),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3235 u64 64),(R Z7036 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u24 Z990 24),Z4467,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1606,Z5377,Z1606,Z1606⟩,⟨(R u113 Z2518 113),Z6436,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3500,(R Z7331 u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,Z7490,(R u65 Z24 65)⟩,⟨Z1017,Z4515,Z1017,Z1017⟩,⟨Z1725,Z5430,Z1725,Z1725⟩,⟨(R u113 Z2554 113),Z6560,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3810,Z7695,(R Z190 u72 72)⟩,⟨(R Z1199 u88 88),(R Z4762 u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1943,Z5558,Z1943,Z1943⟩,⟨(R Z2809 u56 56),Z6756,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4048 u72 72),(R Z7816 u64 64),(R Z455 u77 77)⟩,⟨Z1384,(R Z4892 u72 72),Z1384,Z1384⟩,⟨(R u106 Z2174 106),Z5745,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3025,Z6899,Z3025,Z3025⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4349,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1492 93),Z5181,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6172,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3320,(R Z7127 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,Z7525,(R u1 Z41 1)⟩,⟨Z1042,Z4552,Z1042,Z1042⟩,⟨Z1773,Z5455,Z1773,Z1773⟩,⟨(R u113 Z2602 113),Z6612,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z257,Z3863,Z7728,Z257⟩,⟨(R u29 Z1255 29),(R Z4800 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1969,Z5606,Z1969,Z1969⟩,⟨(R u120 Z2867 120),(R Z6805 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u12 Z521 12),Z4152,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1410,Z5089,Z1410,Z1410⟩,⟨(R Z2210 u44 44),Z5816,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z3061 60),Z6957,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z927,Z4386,Z927,Z927⟩,⟨(R u93 Z1527 93),Z5329,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2474 80),Z6252,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3373,(R Z7206 u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3691,Z7542,Z87⟩,⟨(R u24 Z1111 24),Z4602,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1837,Z5498,Z1837,Z1837⟩,⟨Z2681,Z6676,Z2681,Z2681⟩⟩,⟨⟨(R Z296 u72 72),Z3886,(R Z7749 u44 44),(R Z296 u72 72)⟩,⟨Z1330,(R Z4824 u72 72),Z1330,Z1330⟩,⟨Z2041,Z5653,Z2041,Z2041⟩,⟨Z2893,(R Z6841 u44 44),Z2893,Z2893⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4254,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5113,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u106 Z2270 106),Z6012,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3183,Z7010,Z3183,Z3183⟩⟩,⟨⟨Z968,Z4434,Z968,Z968⟩,⟨(R u29 Z1566 29),Z5354,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),Z6384,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3451,(R Z7271 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,Z7582,(R u65 Z126 65)⟩,⟨Z1148,Z4703,Z1148,Z1148⟩,⟨(R Z1868 u99 99),Z5530,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u120 Z2762 120),Z6723,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4007 u72 72),(R (R (R Z7781 u44 44) u64 64) u99 99),(R u24 Z356 24)⟩,⟨Z1353,(R Z4849 u72 72),Z1353,Z1353⟩,⟨(R u120 Z2070 120),Z5697,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2979,Z6861,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z712 80),Z4308,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1471 29),Z5138,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2316 109),Z6084,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3260 u111 111),Z7054,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u24 Z994 24),Z4471,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1639,Z5385,Z1639,Z1639⟩,⟨Z2522,Z6496,Z2522,Z2522⟩,⟨Z3527,Z7351,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R Z7494 u44 44),(R u65 Z28 65)⟩,⟨Z1024,Z4520,Z1024,Z1024⟩,⟨(R Z1736 u42 42),Z5437,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2558 113),(R Z6568 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3818,(R Z7699 u99 99),(R u1 Z195 1)⟩,⟨(R u24 Z1204 24),(R Z4784 u72 72),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1948,Z5579,Z1948,Z1948⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6766,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u12 Z471 12),Z4132,(R (R Z7822 u44 44) u64 64),(R u12 Z471 12)⟩,⟨Z1391,(R Z4903 u72 72),Z1391,Z1391⟩,⟨(R u106 Z2178 106),Z5756,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3042,(R Z6910 u44 44),Z3042,Z3042⟩⟩,⟨⟨Z900,Z4362,Z900,Z900⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5192,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2365 109),Z6192,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3331,(R Z7145 u44 44),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,(R Z7530 u64 64),(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),Z4567,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1789,Z5463,Z1789,Z1789⟩,⟨(R u113 Z2614 113),(R Z6628 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z267,Z3873,(R Z7733 u99 99),Z267⟩,⟨(R u93 Z1287 93),(R Z4804 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,Z5615,Z1975,Z1975⟩,⟨(R u120 Z2872 120),(R Z6811 u44 44),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u79 Z551 79),Z4166,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1414,Z5093,Z1414,Z1414⟩,⟨(R Z2214 u44 44),Z5868,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6970 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z932,Z4404,Z932,Z932⟩,⟨(R u93 Z1531 93),Z5335,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2479 80),Z6272,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3384,Z7224,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,(R Z7546 u44 44),(R u1 Z91 1)⟩,⟨Z1128,Z4615,Z1128,Z1128⟩,⟨Z1856,Z5509,Z1856,Z1856⟩,⟨(R u113 Z2714 113),Z6692,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,(R Z3980 u72 72),(R Z7762 u64 64),Z300⟩,⟨Z1337,(R Z4829 u72 72),Z1337,Z1337⟩,⟨(R Z2052 u39 39),Z5661,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u113 Z2928 113),(R (R Z6849 u44 44) u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4266,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5118,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u45 Z2297 45),(R Z6028 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3206,(R Z7016 u44 44),Z3206,Z3206⟩⟩,⟨⟨Z979,Z4447,Z979,Z979⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5363,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2510 113),(R Z6400 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3456,(R Z7291 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3764,(R Z7596 u64 64),(R u12 Z146 12)⟩,⟨(R u24 Z1158 24),Z4708,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z1879 45),Z5536,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u120 Z2771 120),Z6729,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4015 u72 72),(R (R Z7790 u64 64) u99 99),(R u24 Z363 24)⟩,⟨Z1357,(R Z4857 u72 72),Z1357,Z1357⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5708,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u106 Z2991 106),(R Z6865 u44 44),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4318,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u29 Z1475 29),Z5146,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z6100 u64 64),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3293,(R Z7086 u99 99),Z3293,Z3293⟩⟩,⟨⟨Z998,Z4479,Z998,Z998⟩,⟨(R u80 Z1648 80),Z5407,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2526 49),Z6512,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3547,(R Z7364 u99 99),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3569,(R Z7381 u44 44),(R u1 Z8 1)⟩,⟨Z1003,Z4506,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5419,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6532 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z160,Z3774,(R Z7622 u64 64),Z160⟩,⟨Z1190,(R Z4753 u72 72),Z1190,Z1190⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5545,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2776 120),(R Z6741 u44 44),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4031 u72 72),(R Z7800 u44 44),(R Z375 u16 16)⟩,⟨Z1369,(R Z4866 u72 72),Z1369,Z1369⟩,⟨(R u106 Z2164 106),Z5719,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u60 Z3004 60),(R Z6877 u64 64),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4327,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u29 Z1483 29),Z5155,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),Z6140,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u120 Z3305 120),Z7092,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,Z7514,(R u65 Z34 65)⟩,⟨Z1035,Z4535,Z1035,Z1035⟩,⟨(R u106 Z1752 106),Z5444,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2578 49),(R Z6584 u99 99),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,Z7710,(R u65 Z232 65)⟩,⟨(R u24 Z1213 24),(R Z4789 u72 72),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1957,Z5589,Z1957,Z1957⟩,⟨(R u120 Z2822 120),Z6793,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u106 Z503 106),Z4142,(R Z7841 u64 64),(R u106 Z503 106)⟩,⟨Z1401,Z5078,Z1401,Z1401⟩,⟨(R u106 Z2184 106),Z5781,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z3047 u124 124),Z6948,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z920,Z4372,Z920,Z920⟩,⟨(R u29 Z1504 29),Z5317,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6212,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3341,(R Z7162 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3658,(R Z7535 u99 99),(R u65 Z65 65)⟩,⟨Z1091,Z4584,Z1091,Z1091⟩,⟨Z1822,Z5472,Z1822,Z1822⟩,⟨(R Z2651 u56 56),(R Z6648 u44 44),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z283,Z3878,Z7742,Z283⟩,⟨Z1316,(R Z4813 u72 72),Z1316,Z1316⟩,⟨(R u103 Z2019 103),Z5624,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 Z2883 120),Z6831,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z558,Z4172,Z558,Z558⟩,⟨(R u12 Z1421 12),Z5102,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2231,Z5980,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6991 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z953,Z4419,Z953,Z953⟩,⟨(R u93 Z1536 93),Z5342,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2491 49),Z6352,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3399,Z7249,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,(R (R Z7551 u44 44) u64 64),(R u1 Z102 1)⟩,⟨Z1141,Z4675,Z1141,Z1141⟩,⟨Z1861,Z5516,Z1861,Z1861⟩,⟨Z2742,(R Z6712 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R Z3996 u72 72),(R Z7771 u99 99),(R (R Z325 u15 15) u39 39)⟩,⟨Z1345,(R Z4838 u72 72),Z1345,Z1345⟩,⟨(R u103 Z2058 103),Z5671,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2946,(R Z6854 u99 99),Z2946,Z2946⟩⟩,⟨⟨(R Z693 u16 16),Z4276,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1460 u76 76),Z5127,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2302 45),Z6052,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3232 u64 64),(R (R Z7021 u44 44) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z986,Z4462,Z986,Z986⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5372,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2515 113),(R Z6424 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3495,(R Z7313 u44 44),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R Z7394 u64 64),(R u65 Z21 65)⟩,⟨(R u24 Z1007 24),Z4511,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5425,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z6548,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z183,Z3797,Z7689,Z183⟩,⟨(R Z1196 u88 88),(R Z4757 u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1936,Z5553,Z1936,Z1936⟩,⟨Z2787,Z6751,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z441 65),(R Z4044 u72 72),(R Z7807 u64 64),(R u65 Z441 65)⟩,⟨Z1381,(R Z4874 u72 72),Z1381,Z1381⟩,⟨(R u106 Z2171 106),Z5738,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3011,Z6890,Z3011,Z3011⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4334,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1488 93),Z5163,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2357 109),Z6160,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3317,(R Z7106 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R Z7522 u99 99),(R u1 Z38 1)⟩,⟨Z1039,Z4548,Z1039,Z1039⟩,⟨(R u106 Z1756 106),Z5452,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2589 49),(R (R Z6600 u64 64) u99 99),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,Z3860,Z7721,Z247⟩,⟨(R (R u24 Z1224 24) u56 56),(R Z4797 u72 72),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z1966,Z5599,Z1966,Z1966⟩,⟨Z2831,(R Z6799 u44 44),Z2831,Z2831⟩⟩,⟨⟨Z512,Z4147,Z512,Z512⟩,⟨Z1407,Z5086,Z1407,Z1407⟩,⟨(R u106 Z2188 106),Z5806,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3051,(R Z6952 u44 44),Z3051,Z3051⟩⟩,⟨⟨Z924,Z4379,Z924,Z924⟩,⟨(R u29 Z1508 29),Z5325,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6228,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3359,(R Z7187 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R Z7539 u44 44),(R u65 Z69 65)⟩,⟨Z1105,Z4598,Z1105,Z1105⟩,⟨Z1830,Z5480,Z1830,Z1830⟩,⟨(R u120 Z2667 120),Z6664,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z293,Z3882,Z7746,Z293⟩,⟨Z1327,(R Z4817 u72 72),Z1327,Z1327⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u111 111),Z5645,(R (R u103 (R Z2028 u99 99) 103) u111 111),(R (R u103 (R Z2028 u99 99) 103) u111 111)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z6838 u64 64),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u12 Z573 12),Z4186,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u60 Z1426 60),Z5106,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2240 u99 99) u111 111),Z6000,(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,⟨(R Z3180 u64 64),(R (R Z7002 u44 44) u99 99),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z960,Z4426,Z960,Z960⟩,⟨(R u29 Z1555 29),Z5351,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2497 49),Z6372,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3434,(R Z7259 u99 99),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,Z7559,(R u65 Z116 65)⟩,⟨(R Z1145 u88 88),Z4691,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1865 u99 99),Z5523,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2754,Z6720,Z2754,Z2754⟩⟩,⟨⟨(R u79 Z343 79),(R Z4003 u72 72),(R (R Z7776 u44 44) u99 99),(R u79 Z343 79)⟩,⟨Z1349,(R Z4844 u72 72),Z1349,Z1349⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5679,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u60 Z2959 60),Z6858,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 Z708 80),Z4295,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5133,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2312 45),Z6072,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,Z7039,Z3237,Z3237⟩⟩,⟨⟨Z991,Z4468,Z991,Z991⟩,⟨(R u24 Z1617 24),Z5380,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2519 113),Z6440,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3501,Z7343,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,Z7491,(R u65 Z25 65)⟩,⟨Z1018,Z4516,Z1018,Z1018⟩,⟨(R Z1733 u42 42),Z5432,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2555 113),Z6564,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3811,(R Z7696 u64 64),(R Z191 u76 76)⟩,⟨Z1200,(R Z4763 u72 72),Z1200,Z1200⟩,⟨Z1945,Z5572,Z1945,Z1945⟩,⟨(R (R Z2810 u39 39) u56 56),Z6758,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z459,Z4126,(R Z7817 u64 64),Z459⟩,⟨Z1385,(R Z4893 u72 72),Z1385,Z1385⟩,⟨(R u106 Z2175 106),Z5746,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3037,(R Z6900 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4350,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1493 93),Z5182,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6179,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3325,(R Z7136 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z7527,(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),Z4553,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1774,Z5458,Z1774,Z1774⟩,⟨(R u113 Z2603 113),Z6616,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z261,Z3864,(R Z7729 u64 64),Z261⟩,⟨(R u29 Z1266 29),(R Z4801 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1971,Z5607,Z1971,Z1971⟩,⟨(R u120 Z2868 120),Z6807,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u12 Z522 12),Z4154,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1411,Z5090,Z1411,Z1411⟩,⟨(R Z2211 u44 44),Z5855,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z3067 60),(R Z6958 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z929,Z4388,Z929,Z929⟩,⟨(R u93 Z1528 93),Z5330,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2476 80),Z6256,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3375,Z7207,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3697,Z7543,Z88⟩,⟨Z1114,Z4603,Z1114,Z1114⟩,⟨(R Z1840 u44 44),Z5501,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2682 49),Z6680,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3938,(R (R Z7753 u44 44) u64 64),(R Z297 u72 72)⟩,⟨Z1333,(R Z4825 u72 72),Z1333,Z1333⟩,⟨Z2043,Z5654,Z2043,Z2043⟩,⟨(R u49 Z2895 49),Z6842,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4256,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u12 Z1430 12),Z5114,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2273,Z6016,Z2273,Z2273⟩,⟨Z3195,Z7011,Z3195,Z3195⟩⟩,⟨⟨Z969,Z4435,Z969,Z969⟩,⟨(R u29 Z1568 29),Z5357,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),Z6388,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3452,(R (R Z7277 u44 44) u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,Z7586,(R u65 Z128 65)⟩,⟨(R u24 Z1149 24),Z4704,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1869 u99 99),Z5531,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u120 Z2763 120),(R Z6724 u44 44),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z357,(R Z4008 u72 72),(R Z7784 u99 99),Z357⟩,⟨Z1354,(R Z4850 u72 72),Z1354,Z1354⟩,⟨(R u120 Z2073 120),Z5700,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u106 Z2982 106),(R Z6862 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z715,Z4310,Z715,Z715⟩,⟨(R u29 Z1472 29),Z5139,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2322 109),Z6088,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3261 u111 111),Z7082,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u24 Z995 24),Z4472,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u80 Z1642 80),Z5388,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2523 49),(R Z6500 u99 99),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3528,(R Z7352 u64 64),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,Z7495,(R u65 Z29 65)⟩,⟨Z1025,Z4530,Z1025,Z1025⟩,⟨(R Z1737 u42 42),Z5438,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2574,(R Z6569 u99 99),Z2574,Z2574⟩⟩,⟨⟨Z218,Z3821,(R Z7703 u99 99),Z218⟩,⟨(R u24 Z1206 24),(R Z4785 u72 72),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1949,Z5580,Z1949,Z1949⟩,⟨(R u120 Z2817 120),(R Z6770 u99 99),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z491,Z4136,(R Z7825 u44 44),Z491⟩,⟨Z1394,Z5073,Z1394,Z1394⟩,⟨(R u106 Z2179 106),Z5759,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3043,(R Z6916 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z904,Z4364,Z904,Z904⟩,⟨Z1500,Z5313,Z1500,Z1500⟩,⟨(R u45 Z2383 45),Z6196,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3332,Z7146,Z3332,Z3332⟩⟩⟩,⟨⟨⟨Z61,Z3649,(R Z7531 u99 99),Z61⟩,⟨(R u93 Z1076 93),Z4568,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1791 u39 39),Z5464,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2616 113),(R Z6632 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z269,Z3874,(R (R Z7734 u44 44) u99 99),Z269⟩,⟨(R u93 Z1292 93),(R Z4807 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,Z5616,Z1976,Z1976⟩,⟨(R u120 Z2874 120),Z6812,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z554,Z4167,Z554,Z554⟩,⟨(R u12 Z1416 12),Z5096,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2215,Z5956,Z2215,Z2215⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6984,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z933,Z4414,Z933,Z933⟩,⟨(R u93 Z1532 93),Z5338,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2480 80),Z6280,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3385,(R Z7226 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R Z7547 u44 44),(R u1 Z92 1)⟩,⟨Z1131,Z4616,Z1131,Z1131⟩,⟨Z1857,Z5510,Z1857,Z1857⟩,⟨(R u113 Z2719 113),Z6696,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z321 u15 15),(R Z3986 u72 72),(R Z7765 u64 64),(R Z321 u15 15)⟩,⟨Z1341,(R Z4832 u72 72),Z1341,Z1341⟩,⟨(R (R Z2053 u39 39) u56 56),Z5662,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u113 Z2933 113),(R Z6850 u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4270,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1440,Z5121,Z1440,Z1440⟩,⟨(R u45 Z2298 45),Z6031,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3207,(R Z7017 u44 44),Z3207,Z3207⟩⟩,⟨⟨Z980,Z4449,Z980,Z980⟩,⟨(R u93 Z1583 93),Z5364,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2511 113),Z6408,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3458,Z7307,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3765,(R (R Z7604 u64 64) u99 99),(R u12 Z152 12)⟩,⟨Z1161,Z4730,Z1161,Z1161⟩,⟨(R Z1894 u39 39),Z5537,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u120 Z2772 120),(R Z6730 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4016 u72 72),(R (R Z7795 u64 64) u99 99),(R u24 Z365 24)⟩,⟨Z1358,(R Z4858 u72 72),Z1358,Z1358⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5711,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u106 Z2992 106),(R (R Z6868 u44 44) u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4319,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u29 Z1476 29),Z5147,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2329,Z6120,Z2329,Z2329⟩,⟨Z3294,Z7087,Z3294,Z3294⟩⟩,⟨⟨Z999,Z4480,Z999,Z999⟩,⟨(R u80 Z1651 80),Z5410,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2527 49),Z6516,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3550,(R (R Z7369 u64 64) u99 99),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R (R Z7382 u44 44) u64 64),(R u1 Z18 1)⟩,⟨Z1004,Z4507,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5420,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6536 u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u12 Z161 12),Z3793,Z7625,(R u12 Z161 12)⟩,⟨Z1192,(R Z4754 u72 72),Z1192,Z1192⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5546,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2778,Z6742,Z2778,Z2778⟩⟩,⟨⟨Z406,(R Z4032 u72 72),(R Z7801 u44 44),Z406⟩,⟨Z1370,(R Z4867 u72 72),Z1370,Z1370⟩,⟨(R u106 Z2165 106),Z5720,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u60 Z3005 60),Z6878,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u80 Z819 80),Z4328,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1484 93),Z5156,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),(R Z6144 u44 44),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3306,Z7093,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z35,Z3619,(R Z7515 u44 44),Z35⟩,⟨(R Z1036 u88 88),Z4536,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u106 Z1753 106),Z5445,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2579 49),(R Z6588 u99 99),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3855,(R Z7711 u64 64),(R u65 Z233 65)⟩,⟨(R u24 Z1215 24),(R Z4790 u72 72),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1960,Z5593,Z1960,Z1960⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6795,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u106 Z504 106),Z4143,Z7844,(R u106 Z504 106)⟩,⟨Z1402,Z5079,Z1402,Z1402⟩,⟨(R u106 Z2185 106),Z5782,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z3048 u124 124),Z6949,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z921,Z4374,Z921,Z921⟩,⟨(R u29 Z1505 29),Z5318,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6216,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3351,Z7165,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R Z7536 u99 99),(R u65 Z66 65)⟩,⟨Z1095,Z4586,Z1095,Z1095⟩,⟨Z1824,Z5475,Z1824,Z1824⟩,⟨(R u120 Z2660 120),(R (R Z6652 u44 44) u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z290,Z3879,Z7743,Z290⟩,⟨Z1321,(R Z4814 u72 72),Z1321,Z1321⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u111 111),Z5638,(R (R u103 (R Z2024 u99 99) 103) u111 111),(R (R u103 (R Z2024 u99 99) 103) u111 111)⟩,⟨(R u120 Z2887 120),(R Z6832 u44 44),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z562 u76 76),Z4182,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u60 Z1422 60),Z5103,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R Z2236 u99 99) u111 111),Z5988,(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6994 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z954,Z4420,Z954,Z954⟩,⟨Z1552,Z5343,Z1552,Z1552⟩,⟨(R u49 Z2493 49),Z6360,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3427,Z7254,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,Z7552,(R u1 Z103 1)⟩,⟨(R Z1142 u88 88),Z4686,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1862,Z5520,Z1862,Z1862⟩,⟨Z2744,Z6713,Z2744,Z2744⟩⟩,⟨⟨(R u79 Z340 79),(R Z3998 u72 72),(R Z7773 u99 99),(R u79 Z340 79)⟩,⟨Z1346,(R Z4839 u72 72),Z1346,Z1346⟩,⟨(R u120 (R u103 Z2059 103) 120),Z5674,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u60 Z2947 60),(R (R Z6855 u64 64) u99 99),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4280,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5128,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2303 45),Z6060,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3233 u64 64),Z7029,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z988,Z4463,Z988,Z988⟩,⟨(R u93 Z1594 93),Z5373,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2516 113),Z6428,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3496,Z7314,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R Z7396 u64 64),(R u65 Z22 65)⟩,⟨(R u24 Z1008 24),Z4512,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5426,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z6552,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3799,(R Z7690 u44 44),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1197 u88 88),(R Z4758 u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1937,Z5554,Z1937,Z1937⟩,⟨Z2802,Z6753,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z446 65),(R Z4046 u72 72),Z7810,(R u65 Z446 65)⟩,⟨Z1382,(R Z4875 u72 72),Z1382,Z1382⟩,⟨(R u106 Z2172 106),Z5741,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3015,Z6893,Z3015,Z3015⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4336,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1489 93),Z5164,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),Z6164,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3318,Z7120,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,Z7523,(R u1 Z39 1)⟩,⟨(R Z1040 u88 88),Z4550,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u106 Z1758 106),Z5453,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2590 49),(R Z6604 u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z249,Z3861,(R Z7722 u64 64),Z249⟩,⟨(R (R u24 Z1226 24) u56 56),(R Z4798 u72 72),(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨Z1967,Z5602,Z1967,Z1967⟩,⟨(R u103 Z2832 103),Z6800,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z516 12),Z4148,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1408,Z5087,Z1408,Z1408⟩,⟨Z2189,Z5809,Z2189,Z2189⟩,⟨(R u60 Z3054 60),Z6953,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z925,Z4380,Z925,Z925⟩,⟨(R u29 Z1509 29),Z5326,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6232 u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3366,Z7202,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,Z7540,(R u65 Z70 65)⟩,⟨(R u24 Z1107 24),Z4599,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1831,Z5494,Z1831,Z1831⟩,⟨(R u120 Z2673 120),Z6668,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z294 u72 72),Z3883,(R Z7747 u64 64),(R Z294 u72 72)⟩,⟨Z1328,(R Z4820 u72 72),Z1328,Z1328⟩,⟨(R (R u103 (R Z2029 u99 99) 103) u111 111),Z5646,(R (R u103 (R Z2029 u99 99) 103) u111 111),(R (R u103 (R Z2029 u99 99) 103) u111 111)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z6839 u99 99),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u12 Z579 12),Z4187,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1427 12),Z5109,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R (R Z2241 u99 99) u111 111),(R Z6004 u44 44),(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨(R Z3181 u64 64),(R (R Z7008 u64 64) u99 99),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z962,Z4427,Z962,Z962⟩,⟨(R u29 Z1557 29),Z5352,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2502 49),(R Z6376 u44 44),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3437,(R (R Z7264 u64 64) u99 99),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R Z7565 u64 64),(R u65 Z117 65)⟩,⟨Z1146,Z4692,Z1146,Z1146⟩,⟨(R Z1866 u99 99),Z5526,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R Z2756 u56 56),Z6721,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z4004 u72 72),(R (R Z7777 u44 44) u99 99),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1350,(R Z4847 u72 72),Z1350,Z1350⟩,⟨Z2067,Z5693,Z2067,Z2067⟩,⟨(R u60 Z2961 60),Z6859,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u80 Z710 80),Z4296,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1468 29),Z5136,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),(R Z6076 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3242,Z7042,Z3242,Z3242⟩⟩,⟨⟨Z992,Z4469,Z992,Z992⟩,⟨(R (R Z1629 u16 16) u64 64),Z5381,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2520 113),Z6444,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3505,(R Z7344 u99 99),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R Z7492 u99 99),(R u65 Z26 65)⟩,⟨Z1019,Z4518,Z1019,Z1019⟩,⟨(R Z1734 u42 42),Z5433,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2556 113),(R Z6565 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3813,(R Z7697 u99 99),(R (R Z192 u72 72) u76 76)⟩,⟨(R u24 Z1202 24),(R Z4766 u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1946,Z5575,Z1946,Z1946⟩,⟨(R (R Z2812 u39 39) u56 56),(R Z6763 u64 64),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R u12 Z460 12),Z4128,(R Z7818 u44 44),(R u12 Z460 12)⟩,⟨Z1388,(R Z4896 u72 72),Z1388,Z1388⟩,⟨(R u106 Z2176 106),Z5752,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3038,Z6903,Z3038,Z3038⟩⟩,⟨⟨Z883,Z4351,Z883,Z883⟩,⟨(R u93 Z1495 93),Z5185,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2363 109),Z6180,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3327,(R (R Z7138 u44 44) u99 99),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,Z7528,(R u1 Z43 1)⟩,⟨(R u29 Z1056 29),Z4555,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1787 u39 39),Z5459,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2605 113),Z6620,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z262,Z3866,(R Z7731 u64 64),Z262⟩,⟨(R u93 Z1281 93),(R Z4802 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,Z5608,Z1972,Z1972⟩,⟨(R u120 Z2869 120),(R Z6809 u99 99),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z538 u15 15),Z4155,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1412,Z5091,Z1412,Z1412⟩,⟨(R Z2212 u44 44),Z5856,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6960,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z930,Z4402,Z930,Z930⟩,⟨(R u93 Z1529 93),Z5331,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2477 80),(R Z6260 u99 99),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3378,Z7209,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3703,Z7544,(R u1 Z89 1)⟩,⟨Z1120,Z4604,Z1120,Z1120⟩,⟨(R Z1843 u44 44),Z5502,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2708 113),Z6684,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z298,(R Z3978 u72 72),(R Z7758 u64 64),Z298⟩,⟨Z1335,(R Z4827 u72 72),Z1335,Z1335⟩,⟨Z2045,Z5657,Z2045,Z2045⟩,⟨(R u113 Z2921 113),(R Z6847 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4258,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u60 Z1431 60),Z5116,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u106 Z2279 106),Z6020,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3198,Z7014,Z3198,Z3198⟩⟩,⟨⟨Z970,Z4436,Z970,Z970⟩,⟨(R u93 Z1580 93),Z5358,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),Z6392,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3454,(R Z7282 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3762,(R Z7587 u64 64),(R Z139 u99 99)⟩,⟨(R u24 Z1154 24),Z4706,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1870,Z5532,Z1870,Z1870⟩,⟨(R u120 Z2764 120),Z6725,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4012 u72 72),(R (R Z7786 u64 64) u99 99),(R u24 Z359 24)⟩,⟨Z1355,(R Z4853 u72 72),Z1355,Z1355⟩,⟨Z2083,Z5701,Z2083,Z2083⟩,⟨(R u106 Z2989 106),(R Z6863 u44 44),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z722 u77 77),Z4312,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1473 29),Z5142,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),Z6092,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3263 u111 111),Z7084,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u24 Z996 24),Z4476,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u80 Z1644 80),Z5389,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2524 49),Z6504,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3545,(R Z7361 u64 64),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3615,(R Z7500 u64 64),(R u65 Z30 65)⟩,⟨Z1029,Z4531,Z1029,Z1029⟩,⟨(R u106 Z1749 106),Z5441,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2575,(R Z6572 u99 99),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R (R Z7704 u64 64) u99 99),(R u65 Z221 65)⟩,⟨(R u24 Z1207 24),(R Z4786 u72 72),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1950,Z5586,Z1950,Z1950⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6771,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u106 Z492 106),Z4138,(R (R Z7826 u44 44) u64 64),(R u106 Z492 106)⟩,⟨Z1395,Z5074,Z1395,Z1395⟩,⟨(R u106 Z2180 106),Z5760,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3044,Z6918,Z3044,Z3044⟩⟩,⟨⟨Z905,Z4366,Z905,Z905⟩,⟨(R u29 Z1501 29),Z5314,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2385 45),(R Z6200 u99 99),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3333,(R Z7151 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R (R Z7532 u44 44) u99 99),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),Z4571,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,Z5467,Z1818,Z1818⟩,⟨(R Z2626 u99 99),(R Z6636 u44 44),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z270,Z3875,(R Z7735 u99 99),Z270⟩,⟨(R u93 Z1293 93),(R Z4808 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2006 103),Z5619,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u120 Z2877 120),(R Z6817 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u79 Z555 79),Z4169,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u60 Z1417 60),Z5097,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2218,Z5964,Z2218,Z2218⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6985 u44 44),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z934,Z4415,Z934,Z934⟩,⟨(R u93 Z1533 93),Z5339,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2481 80),Z6284,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3392,Z7240,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3721,(R Z7548 u44 44),(R u1 Z99 1)⟩,⟨Z1138,Z4619,Z1138,Z1138⟩,⟨Z1858,Z5511,Z1858,Z1858⟩,⟨(R u113 Z2720 113),(R Z6700 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R Z3990 u72 72),(R Z7767 u64 64),(R (R Z322 u15 15) u39 39)⟩,⟨Z1342,(R Z4833 u72 72),Z1342,Z1342⟩,⟨(R (R Z2054 u39 39) u56 56),Z5663,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u113 Z2934 113),(R Z6851 u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4272,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1441,Z5122,Z1441,Z1441⟩,⟨(R u45 Z2299 45),Z6032,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3208,(R Z7018 u44 44),Z3208,Z3208⟩⟩,⟨⟨Z983,Z4450,Z983,Z983⟩,⟨(R u93 Z1590 93),Z5367,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),Z6412,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3488,Z7310,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z154,Z3767,(R Z7611 u64 64),Z154⟩,⟨Z1167,Z4731,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5540,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2773 120),Z6737,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z366,(R Z4025 u72 72),(R (R Z7796 u64 64) u99 99),Z366⟩,⟨Z1359,(R Z4859 u72 72),Z1359,Z1359⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5712,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z2994 u124 124),Z6871,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4320,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u29 Z1477 29),Z5148,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),Z6128,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u120 Z3298 120),(R Z7088 u44 44),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u24 Z1000 24),Z4492,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1654 u88 88),Z5411,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2528 49),Z6520,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3563,(R Z7370 u44 44),Z3563,Z3563⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41477 ok41477)
